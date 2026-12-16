module

public import Proofs.Beal.VariableOrbitProjectEndpoint
public import Proofs.Beal.VariableOrbitProjectWeight
import Mathlib.Tactic

/-! # A local test at every place forces a contradiction after global negative division -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectDescent
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableSplitThirdChain (D)
open VariableOrbitProjectKernel (Cyclic norm)
open VariableOrbitProjectChain (localize stay)
open VariableOrbitProjectEndpoint (prior)

variable {J H L K : Type*} [CommGroup J] [CommGroup H] [CommGroup L] [CommGroup K]
  {q d n b : ℕ} {ρ j φ σ : J →* J} {χ : J →* H} {Z : J}

/-- Strictly earlier steps have trivial character at the chosen place.
At the last step this same place detects a nontrivial class. -/
def Profile (ρ j : J →* J) (χ : J →* H) (Z : J) (n : ℕ) (ℓ : H →* K) : Prop :=
  ∀ (i : ℕ) (x : J), i ≤ n → norm j 2 x=1 → (D ρ)^[i] x=Z →
    (ℓ (χ x)=1 ↔ i<n)

theorem profile (c : Cyclic q 2 ρ j) (r : Function.Commute ρ φ) (h : Function.Commute j φ)
    {τ ψ : L →* L} {f : J →* L} {ω : L →* K} {ℓ : H →* K}
    (turn : Function.Semiconj f ρ τ) (frob : Function.Semiconj f φ ψ)
    (cy : Cyclic q d τ ψ) (inv : ∀ x, ω (τ x)=ω x)
    (transfer : ∀ x, ℓ (χ x)=ω (f x)) (proj : norm φ d Z=1)
    (tower : ∃ y : L, (D τ)^[n] y=f Z ∧ norm ψ d y=1 ∧ ω y≠1) :
    Profile ρ j χ Z n ℓ := by
  obtain ⟨y,hy,ny,nz⟩ := tower
  intro i x le neg hx
  have nx := stay c r h neg (by rw [hx,proj] : norm φ d ((D ρ)^[i] x)=1)
  rw [transfer]
  rcases le.eq_or_lt with rfl|lt
  · rw [localize turn frob cy nx ny (by rw [hx,hy] :
      f ((D ρ)^[i] x)=(D τ)^[i] y)]
    simp [nz]
  exact iff_of_true (prior turn frob cy inv lt nx ny (by rw [hx,hy])) lt

theorem contradiction {ι : Type*} [Nonempty ι] {M : ι → Type*} [∀ v, CommGroup (M v)]
    (ℓ : ∀ v, H →* M v)
    (c : Cyclic q 2 ρ j) (inv : ∀ x, χ (ρ x)=χ x)
    (conj : Function.Semiconj σ ρ ρ^[b]) (cm : Function.Commute σ j)
    (start : norm j 2 Z=1) (fix : σ Z=Z)
    (places : ∀ v, Profile ρ j χ Z n (ℓ v))
    (divide : ∀ x : J, norm j 2 x=1 → χ x=1 → ∃ y, norm j 2 y=1 ∧ D ρ y=x)
    (classes : ∀ (i : ℕ) (x : J), i≤n → norm j 2 x=1 → χ (σ x)^(b^i:ℕ)=χ x →
      (i<n → ∀ v, ℓ v (χ x)=1) → χ x=1) : False := by
  have claim (i : ℕ) (le : i≤n) : ∃ x, norm j 2 x=1 ∧ (D ρ)^[i] x=Z ∧ χ x=1 := by
    have chain : ∃ x, norm j 2 x=1 ∧ (D ρ)^[i] x=Z := by
      induction i with
      | zero => exact ⟨Z,start,rfl⟩
      | succ i ih =>
        obtain ⟨x,hx,ex⟩ := ih (by omega)
        have wt := VariableOrbitProjectWeight.weight c inv conj cm hx
          (i:=i) (by rw [ex,fix])
        have trivial := classes i x (by omega) hx wt (fun lt v =>
          (places v i x (by omega) hx ex).mpr lt)
        obtain ⟨y,hy,ey⟩ := divide x hx trivial
        exact ⟨y,hy,by rw [Function.iterate_succ_apply,ey,ex]⟩
    obtain ⟨x,hx,ex⟩ := chain
    exact ⟨x,hx,ex,classes i x le hx
      (VariableOrbitProjectWeight.weight c inv conj cm hx (i:=i) (by rw [ex,fix]))
      (fun lt v => (places v i x le hx ex).mpr lt)⟩
  obtain ⟨x,hx,ex,t⟩ := claim n le_rfl
  let v : ι := Classical.arbitrary _
  exact lt_irrefl n ((places v n x le_rfl hx ex).mp (by rw [t,map_one]))

#print axioms profile
#print axioms contradiction

end
end Proofs.Beal.VariableOrbitProjectDescent
