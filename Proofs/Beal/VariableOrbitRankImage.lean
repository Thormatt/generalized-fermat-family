module

public import Proofs.Beal.VariableOrbitRankReads
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

/-! # A lower bound on a family of endpoints from independent tangents

A single projection of the endpoint group suffices. Realizing the
readings of a family is enough to realize every linear combination.
Uniqueness modulo the branch value gives an injection into the group.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankImage
noncomputable section
open VariableOrbitRankDigit VariableOrbitRankReads VariableCusp VariableCover

variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [Algebra (ZMod q) K]
    {R L k : Type*} [CommRing R] [Field L] [Field k] [CharP L q]
    {A C : Type*} [CommGroup A] [CommGroup C]
    {π : R →+* L} {ι : R →+* k} {η : PowerClasses q k →* C} {i : K →+* L}
    {s : L} {T : PowerClasses q k} {I : Type*} [Fintype I]
    (r : A →* C) (f : K →ₗ[ZMod q] K) {v : I → K}

theorem combine {a : I → A}
    (h : ∀ j, Records q π ι η i s (r (a j)) (f (v j))) (c : I → ZMod q) :
    Records q π ι η i s (r (∏ j, a j ^ (c j).val)) (f (Fintype.linearCombination (ZMod q) v c)) := by
  rw [map_prod,Fintype.linearCombination_apply,map_sum]
  apply Records.product
  intro j _
  rw [map_pow,map_smul]
  have smul : c j • f (v j) = (c j).val • f (v j) :=
    (congrArg (fun d : ZMod q => d • f (v j)) (ZMod.natCast_zmod_val (c j))).symm.trans
      (Nat.cast_smul_eq_nsmul (ZMod q) _ _)
  rw [smul]
  exact (h j).pow _

variable (two : (2:L) ≠ 0) (ht : Reads q π ι T (2*s))
    (ker : ∀ U, η U=1 → ∃ n : ℤ, U=T^n)
    (det : ∀ y, Reads q π ι 1 y → y=0)

include two ht ker det

theorem embed (h : ∀ j, ∃ a, Records q π ι η i s (r a) (f (v j))) :
    Nonempty (LinearMap.range (f.comp (Fintype.linearCombination (ZMod q) v)) ↪ A) := by
  choose a ha using h
  have exists_read (y : LinearMap.range (f.comp (Fintype.linearCombination (ZMod q) v))) :
      ∃ x, Records q π ι η i s (r x) y.val := by
    obtain ⟨c,hc⟩ := y.property
    rw [←hc]
    exact ⟨_,combine r f ha c⟩
  choose x hx using exists_read
  refine ⟨⟨x,?_⟩⟩
  intro y z e
  have h' := hx y
  rw [e] at h'
  exact Subtype.ext (Records.unique two ht ker det h' (hx z))

variable [CharP K q] [Finite A] {s₀ B : K}

theorem card (ns : s₀≠0) (nb : B≠0) (M : K) (ind : LinearIndependent (ZMod q) v)
    (h : ∀ j, ∃ a, Records q π ι η i s (r a) (digit q s₀ B M (v j))) :
    q^Fintype.card I ≤ q * Nat.card A := by
  obtain ⟨e⟩ := embed r (digit q s₀ B M) two ht ker det h
  have b := VariableOrbitRankDigit.card q ns nb M _ ind.fintypeLinearCombination_injective
  rw [Nat.card_fun,Nat.card_zmod,Nat.card_eq_fintype_card] at b
  exact b.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective e e.injective))

#print axioms combine
#print axioms embed
#print axioms card
end
end Proofs.Beal.VariableOrbitRankImage
