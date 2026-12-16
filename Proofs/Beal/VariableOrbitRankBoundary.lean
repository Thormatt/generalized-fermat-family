module

public import Proofs.Beal.VariableOrbitRankDivisionStep
import Mathlib.Tactic

/-! # The first and last division layers and the bound on the first local kernel -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankBoundary
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableOrbitRankFiltration (F W)
variable {q i n m : ℕ} {G J L C A U : Type*}
  [CommGroup G] [CommGroup J] [CommGroup L] [CommGroup C] [CommGroup A] [CommGroup U]
set_option maxHeartbeats 1700000
variable (loc : G →* L) (red : G →* C) (inc : G →* J) (D : J →* J) (χ : J →* U)

open VariableOrbitRankDivisionStep (layer Eligible)

theorem start (q : ℕ) : layer loc red inc D q 0 = (F q loc red 1 : Set C) := by
  ext c
  constructor
  · rintro ⟨x,y,_,e,l,_⟩
    exact ⟨x,y,e,by rw [pow_one];exact l⟩
  rintro ⟨x,y,e,l⟩
  exact ⟨x,y,inc x,e,by rw [pow_one] at l;exact l,rfl⟩

theorem saturated (σ : J →* J) (fixed : ∀ x, σ (inc x)=inc x)
    (full : ∀ z, σ z=z → ∃ x, z=inc x)
    (inj : Function.Injective inc) (power : Function.Injective (fun z : J => z^q))
    (kill : ∀ x, (red x)^q=1) (x : G) (z : J) (h : inc x=z^q) : red x=1 := by
  have sz : σ z=z := power (by change (σ z)^q=z^q;rw [←map_pow,←h,fixed])
  obtain ⟨y,rfl⟩ := full z sz
  rw [←map_pow] at h
  rw [inj h,map_pow,kill]

theorem bottom (sat : ∀ x z, inc x=z^q → red x=1)
    (img : ∀ z, ∃ y, D^[n] z=y^q) : Subsingleton (layer loc red inc D q n) := by
  have zero (c : layer loc red inc D q n) : c.val=1 := by
    obtain ⟨x,_,z,e,_,h⟩ := c.property
    obtain ⟨y,r⟩ := img z
    exact e.symm.trans (sat x y (h.trans r))
  exact ⟨fun c d => Subtype.ext ((zero c).trans (zero d).symm)⟩

theorem bound (sat : ∀ x z, inc x=z^q → red x=1)
    (img : ∀ z, ∃ y, D^[n] z=y^q) (div : ∀ z, χ z=1 → ∃ a, z=D a)
    (V : ℕ → Set U) (fin : ∀ i<n, Finite (V i))
    (ok : ∀ i<n, Eligible loc inc D χ q i (V i)) :
    Finite (F q loc red 1) ∧ Nat.card (F q loc red 1) ≤ ∏ i ∈ range n, Nat.card (V i) := by
  have a := VariableOrbitRankLayers.product
    (fun i => ↥(layer loc red inc D q i)) (fun i => ↥(V i))
    (bottom loc red inc D sat img) fin
    (fun i hi => VariableOrbitRankDivisionStep.embed loc red inc D χ div (V i) (ok i hi))
  simp only [start] at a
  exact a

#print axioms saturated
#print axioms bound

end
end Proofs.Beal.VariableOrbitRankBoundary
