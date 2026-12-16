module

public import Proofs.Beal.VariableOrbitRankLeading
public import Proofs.Beal.VariableOrbitRankDifference
import Mathlib.Tactic

/-! # Realizing the span of leading coefficients in a group of endpoints

Only one projection of that group needs to realize the readings. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRationalImage
noncomputable section

open VariableCover (PowerClasses)
open VariableOrbitRankLeading (Reads zero)
open VariableOrbitRankDifference (gap four)
open VariableOrbitRankRational (value labels)
open VariableOrbitJacobiLinear (Certificate)

variable {q : ℕ} [hq : Fact q.Prime]
    {K R k : Type*} [Field K] [Algebra (ZMod q) K] [CommRing R] [Field k] [Algebra R k]
    {A : Type*} [CommGroup A] {I : Type*} [Fintype I]
    (r : A →* PowerClasses q k) {red : R →+* K} {π : R}
    (ker : ∀ x, red x=0 ↔ π ∣ x)
include ker

theorem combine (f : K →ₗ[ZMod q] K) {v : I → K} {a : I → A}
    (h : ∀ j, Reads q red π (r (a j)) (f (v j))) (c : I → ZMod q) :
    Reads q red π (r (∏ j, a j ^ (c j).val)) (f (Fintype.linearCombination (ZMod q) v c)) := by
  rw [map_prod,Fintype.linearCombination_apply,map_sum]
  apply Reads.product (zero ker)
  intro j _
  rw [map_pow,map_smul]
  have smul : c j • f (v j) = (c j).val • f (v j) :=
    (congrArg (fun d : ZMod q => d • f (v j)) (ZMod.natCast_zmod_val (c j))).symm.trans
      (Nat.cast_smul_eq_nsmul (ZMod q) _ _)
  rw [smul]
  exact (h j).pow (zero ker) _

variable [CharP K q] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R] [IsFractionRing R k]
    (ram : π^(q-1) ∣ (q:R)) (nz : π≠0)

include ram nz

theorem embed (f : K →ₗ[ZMod q] K) {v : I → K}
    (h : ∀ j, ∃ a, Reads q red π (r a) (f (v j))) :
    Nonempty (LinearMap.range (f.comp (Fintype.linearCombination (ZMod q) v)) ↪ A) := by
  choose a ha using h
  have exists_read (y : LinearMap.range (f.comp (Fintype.linearCombination (ZMod q) v))) :
      ∃ x, Reads q red π (r x) y.val := by
    obtain ⟨c,hc⟩ := y.property
    rw [←hc]
    exact ⟨_,combine r ker f ha c⟩
  choose x hx using exists_read
  refine ⟨⟨x,?_⟩⟩
  intro y z e
  have h' := hx y
  rw [e] at h'
  exact Subtype.ext (h'.unique ker ram nz (hx z))

theorem card [Finite A] {p : ℕ} [Fact p.Prime] {c w : K}
    (nc : c≠0) (hw : IsPrimitiveRoot w p) (big : 32 < p) (ne : p ≠ q)
    (large : 2 < q) {L : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) L)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p) = p-1)
    (h : ∀ j, ∃ a, Reads q red π (r a) (gap q c (value w (labels p j)))) :
    q^3 ≤ Nat.card A := by
  obtain ⟨e⟩ := embed r ker ram nz (gap q c) h
  have b := Nat.card_le_card_of_injective e e.injective
  rw [Module.natCard_eq_pow_finrank (K:=ZMod q),Nat.card_zmod] at b
  exact (Nat.pow_le_pow_right hq.out.pos (four nc hw big ne large base degree size)).trans b

#print axioms combine
#print axioms embed
#print axioms card

end
end Proofs.Beal.VariableOrbitRankRationalImage
