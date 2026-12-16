module

public import Proofs.Beal.VariableOrbitRankIndex
public import Proofs.Beal.VariableOrbitRankAudit
import Mathlib.Tactic

/-! # An arithmetic rank bound over the fixed field at conductor pq

The negative q-torsion count used in the endpoint audit is a q-power
dividing the numerator of h(F)/h(D), where D is the subfield fixed by
the remaining involution. In particular q² not dividing that numerator
is a sufficient condition for a count of at most q.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankCriterion
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

open NumberField
open VariableAwayFields (Range z z_primitive j_z)
open VariableOrbitRankSubfield (F θ₀)
open VariableOrbitRankAudit (count)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)

abbrev realField := IntermediateField.fixedField (Subgroup.zpowers (θ₀ E h).toRatAlgEquiv)

abbrev D := ↥(realField E h)

def numerator := VariableRelativeClasses.numerator (D E h) (F E h)

theorem fixed (x : D E h) :
    θ₀ E h (algebraMap (D E h) (F E h) x) = algebraMap (D E h) (F E h) x := by
  have hx : (x : F E h) ∈ IntermediateField.fixedField
      (Subgroup.zpowers (θ₀ E h).toRatAlgEquiv) := x.property
  rw [IntermediateField.mem_fixedField_iff,Subgroup.forall_mem_zpowers] at hx
  exact (MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy
    (g := (θ₀ E h).toRatAlgEquiv)).mp hx

theorem degree : Module.finrank (D E h) (F E h) = 2 := by
  refine (IntermediateField.finrank_fixedField_eq_card
    (Subgroup.zpowers (θ₀ E h).toRatAlgEquiv)).trans ((Nat.card_zpowers _).trans ?_)
  apply orderOf_eq_prime_iff.mpr
  constructor
  · rw [sq]
    exact AlgEquiv.ext (VariableOrbitRankSubfield.square E h)
  · intro he
    let t : F E h := ⟨z E h,(VariableOrbitRankSubfield.mem_fixed E h _).mpr
      (VariableOrbitRankInvolutions.τ_z E h)⟩
    have ht : θ₀ E h t = t := DFunLike.congr_fun he t
    have hz : (z E h)⁻¹ = z E h :=
      (j_z E h (z_primitive E h).pow_eq_one).symm.trans (congrArg Subtype.val ht)
    have hd : p ∣ 2 := by
      apply ((z_primitive E h).pow_eq_one_iff_dvd 2).mp
      rw [sq]
      exact (congrArg (· * z E h) hz.symm).trans
        (inv_mul_cancel₀ ((z_primitive E h).ne_zero hp.out.ne_zero))
    exact Nat.not_dvd_of_pos_of_lt (by decide) h.odd hd

theorem prime_power : ∃ n : ℕ, count E h = q^n :=
  VariableOrbitRankMinus.prime_power (q:=q) (θ₀ E h)

variable [ho : Fact (Odd q)]
include ho

theorem dvd : count E h ∣ numerator E h := by
  have cop : q.Coprime (Module.finrank (D E h) (F E h)) := by
    rw [degree]
    exact ho.out.coprime_two_right
  exact VariableOrbitRankIndex.dvd _ _ cop _ (fixed E h) ho.out

theorem threshold {r : ℕ} (test : ¬ q^(r+1) ∣ numerator E h) :
    count E h ≤ q^r := by
  obtain ⟨n,hn⟩ := prime_power E h
  have d := dvd E h
  rw [hn] at d ⊢
  apply Nat.pow_le_pow_right hq.out.pos
  exact le_of_not_gt fun lt => test ((pow_dvd_pow q lt).trans d)

theorem bound (test : ¬ q^2 ∣ numerator E h) : count E h ≤ q := by
  simpa only [pow_one] using threshold E h (r:=1) test

#print axioms fixed
#print axioms degree
#print axioms prime_power
#print axioms dvd
#print axioms threshold
#print axioms bound

end
end Proofs.Beal.VariableOrbitRankCriterion
