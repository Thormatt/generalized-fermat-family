module

public import Proofs.Beal.VariableOrbitRayUnitIndex
public import Proofs.Beal.VariableOrbitBasis
import Mathlib.Tactic

/-! # An embedded circular-unit test controls the real class number -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayUnitTransfer
open NumberField VariableRealFactor VariableUnits VariableOrbitRayUnitIndex
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] {z : K} (hz : IsPrimitiveRoot z p)
local notation "U" => (O K)ˣ

/-- The congruence tested by `VariableUnits.unit_detection_of_embed`. -/
abbrev Test (q : ℕ) (hz : IsPrimitiveRoot z p) : Prop :=
  ∀ (e : Word p q) (w : 𝓞 K) (r : ℤ), ¬ (q : ℤ) ∣ r →
    (q : 𝓞 K)^2 ∣ (∏ i, embed K (circular hz i : O K) ^ (e i).val) * w^q - (r : 𝓞 K) →
      e = 0

theorem independent (test : Test q hz) (e : Word p q)
    (power : ∃ w : U, unitWord hz e = w^q) : e = 0 := by
  obtain ⟨w,eq⟩ := power
  refine test e (embed K (w⁻¹ : U)) 1 ((Nat.prime_iff_prime_int.mp hq.out).not_dvd_one) ?_
  have zero : (unitWord hz e : O K) * ((w⁻¹ : U) : O K)^q - (1 : O K) = 0 := by
    rw [eq,Units.val_pow_eq_pow_val,←mul_pow,Units.mul_inv,one_pow,sub_self]
  have image := congrArg (embed K) zero
  simp only [unitWord,Units.coe_prod,Units.val_pow_eq_pow_val,map_sub,map_mul,
    map_prod,map_pow,map_one,map_zero] at image
  rw [Int.cast_one,image]
  exact dvd_zero _

variable [IsCMField K] [IsCyclotomicExtension {p} ℚ K]

/-- Surjectivity of q-th powers on the quotient also proves finite index. -/
theorem index (hl : 2 < q)
    (ind : ∀ e : Word p q, (∃ w : U, unitWord hz e = w^q) → e = 0) :
    ¬ q ∣ (generated hz).index := by
  rw [Subgroup.index_eq_card]
  apply VariableOrbitBasis.card_prime_to
  intro y
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (generated hz) y
  obtain ⟨e,w,val⟩ := representatives hz (hq.out.odd_of_ne_two hl.ne') ind a
  have inside : unitWord hz e ∈ generated hz :=
    (generated hz).prod_mem fun i _ => (generated hz).pow_mem (mem hz i) _
  refine ⟨QuotientGroup.mk' (generated hz) w,?_⟩
  have one : QuotientGroup.mk' (generated hz) (unitWord hz e)=1 :=
    (QuotientGroup.eq_one_iff _).mpr inside
  rw [val,map_mul,map_pow,one]
  exact (_root_.one_mul ((QuotientGroup.mk' (generated hz) w)^q)).symm

theorem of_independent (hl : 2 < q) (idx : Index p K)
    (ind : ∀ e : Word p q, (∃ w : U, unitWord hz e = w^q) → e = 0) :
    ¬ q ∣ classNumber (F K) :=
  fun dvd => index hz hl ind (dvd.trans (at_root hz idx))

theorem real_class (hl : 2 < q) (idx : Index p K) (test : Test q hz) :
    ¬ q ∣ classNumber (F K) :=
  of_independent hz hl idx (independent hz test)

#print axioms independent
#print axioms index
#print axioms of_independent
#print axioms real_class

end
end Proofs.Beal.VariableOrbitRayUnitTransfer
