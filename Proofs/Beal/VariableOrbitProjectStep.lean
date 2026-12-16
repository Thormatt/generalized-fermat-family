module

public import Proofs.Beal.VariableOrbitProjectIncrement
import Mathlib.Tactic

/-! # Lifting one residue digit in the projected interpolation system -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectStep
open MvPolynomial VariableOrbitProjectIncrement
noncomputable section

variable {I J R k : Type*} [Fintype I] [CommRing R] [CommRing k]
    {π : R} {red : R →+* k} (surj : Function.Surjective red)
    (ker : ∀ x, red x = 0 ↔ π ∣ x)
    {F : J → MvPolynomial I R} {b : J → k} {A : J → I → k}
    (aff : ∀ j, map red (F j) = C (b j) + ∑ i, C (A j i) * X i)
    (onto : Function.Surjective (fun u : I → k => fun j => ∑ i, A j i * u i))

include surj ker aff onto

/-- Surjectivity is enough, since any choice of next digit can then be refined. -/
theorem step {x : I → R} {n : ℕ} (h : ∀ j, π^n ∣ eval x (F j)) :
    ∃ z : I → R, (∀ i, π^n ∣ z i - x i) ∧ ∀ j, π^(n+1) ∣ eval z (F j) := by
  choose w hw using h
  obtain ⟨u,hu⟩ := onto (fun j => -red (w j))
  choose y hy using fun i => surj (u i)
  refine ⟨fun i => x i + π^n * y i,fun i => by simp,?_⟩
  intro j
  choose a ha using fun i => surj (A j i)
  obtain ⟨d,hd⟩ := surj (b j)
  have row : map red (F j) = C (red d) + ∑ i, C (red (a i)) * X i := by
    simp only [hd,ha,aff]
  obtain ⟨E,hE⟩ := scaled ker row x y (π^n)
  have div : π ∣ w j + ∑ i, a i * y i := by
    apply (ker _).mp
    have eq : ∑ i, A j i * u i = -red (w j) := congrFun hu j
    simp only [map_add,map_sum,map_mul,ha,hy,eq,add_neg_cancel]
  obtain ⟨a',ha'⟩ := div
  refine ⟨a'+E,?_⟩
  rw [hE,hw,← mul_add,← add_assoc,ha',pow_succ,← mul_add,mul_assoc]

theorem sequence {x : I → R} (h : ∀ j, π ∣ eval x (F j)) :
    ∃ f : ℕ → I → R, f 0 = x ∧
      (∀ n i, π^(n+1) ∣ f (n+1) i - f n i) ∧
      ∀ n j, π^(n+1) ∣ eval (f n) (F j) := by
  let T (n : ℕ) := {v : I → R // ∀ j, π^(n+1) ∣ eval v (F j)}
  have next (n : ℕ) (v : T n) :
      ∃ w : T (n+1), ∀ i, π^(n+1) ∣ w.val i - v.val i := by
    obtain ⟨w,change,better⟩ := step surj ker aff onto v.property
    exact ⟨⟨w,better⟩,change⟩
  choose advance ha using next
  let f (n : ℕ) : T n := Nat.rec (motive := T) ⟨x,by simpa using h⟩ advance n
  exact ⟨fun n => (f n).val, rfl, fun n => ha n (f n), fun n => (f n).property⟩

#print axioms step
#print axioms sequence
end
end Proofs.Beal.VariableOrbitProjectStep
