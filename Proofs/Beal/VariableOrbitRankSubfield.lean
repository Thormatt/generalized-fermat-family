module

public import Proofs.Beal.VariableOrbitRankInvolutions
import Mathlib.Tactic

/-! # The field fixed by inversion on the q-th roots

The p-inversion commutes with the tame involution and hence restricts
to the quadratic fixed field. Only the q-th roots are used to show that
the tame involution acts nontrivially.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankSubfield
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

open NumberField VariableAwayFields
open VariableOrbitRankInvolutions (τ)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)

abbrev fixedField := IntermediateField.fixedField (Subgroup.zpowers (τ E h).toRatAlgEquiv)

abbrev F := ↥(fixedField E h)

theorem mem_fixed (x : E) : x ∈ fixedField E h ↔ τ E h x = x := by
  rw [fixedField,IntermediateField.mem_fixedField_iff,Subgroup.forall_mem_zpowers]
  exact MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy (g := (τ E h).toRatAlgEquiv)

theorem fixed (x : F E h) :
    τ E h (algebraMap (F E h) E x) = algebraMap (F E h) E x :=
  (mem_fixed E h x).mp x.property

theorem preserve (x : F E h) : j E h x ∈ fixedField E h := by
  rw [mem_fixed, ← (VariableOrbitRankInvolutions.field E h).2.2 x, (mem_fixed E h x).mp x.property]

def θ₀ : F E h ≃+* F E h where
  toFun x := ⟨j E h x,preserve E h x⟩
  invFun x := ⟨j E h x,preserve E h x⟩
  left_inv x := Subtype.ext ((VariableOrbitRankInvolutions.field E h).1 x)
  right_inv x := Subtype.ext ((VariableOrbitRankInvolutions.field E h).1 x)
  map_mul' x y := Subtype.ext (map_mul (j E h) (x:E) (y:E))
  map_add' x y := Subtype.ext (map_add (j E h) (x:E) (y:E))

theorem compat (x : F E h) :
    j E h (algebraMap (F E h) E x) = algebraMap (F E h) E (θ₀ E h x) := rfl

theorem square : Function.Involutive (θ₀ E h) :=
  fun x => Subtype.ext ((VariableOrbitRankInvolutions.field E h).1 x)

variable [ho : Fact (Odd q)]

include ho in
theorem order : orderOf (τ E h).toRatAlgEquiv = 2 := by
  apply orderOf_eq_prime_iff.mpr
  constructor
  · rw [sq]
    exact AlgEquiv.ext fun x => (VariableOrbitRankInvolutions.field E h).2.1 x
  · intro he
    have hx := VariableOrbitRankInvolutions.τ_xi E h
    change (τ E h).toRatAlgEquiv (xi E h) = _ at hx
    rw [he,AlgEquiv.one_apply] at hx
    have hd : q ∣ 2 := by
      apply ((xi_primitive E h).pow_eq_one_iff_dvd 2).mp
      rw [sq]
      exact (congrArg (· * xi E h) hx).trans
        (inv_mul_cancel₀ ((xi_primitive E h).ne_zero hq.out.ne_zero))
    exact hq.out.not_dvd_one ((Nat.coprime_two_right.mpr ho.out).gcd_eq_one ▸
      Nat.dvd_gcd (dvd_refl q) hd)

include ho in
theorem degree : Module.finrank (F E h) E = 2 :=
  (IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers (τ E h).toRatAlgEquiv)).trans
    ((Nat.card_zpowers _).trans (order E h))

#print axioms compat
#print axioms square
#print axioms degree

end
end Proofs.Beal.VariableOrbitRankSubfield
