module

public import Proofs.Beal.VariableOrbitProjectShort
public import Proofs.Beal.VariableSlopeSieve
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Tactic

/-! # Rational reconstruction by the real norm -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectRecover
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableRealFactor VariableUnits
open VariableOrbitRayUnitTransfer (Test)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] {z : K} (hz : IsPrimitiveRoot z p)
variable [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
local notation "δ" => delta hz
local notation "η" => (4-δ)
local notation "Ω" => O K
local notation "ι" => embed K

open Finset Polynomial IsCyclotomicExtension.Rat
include hz

omit [IsCMField K] in
private theorem product (a b : ℤ) :
    (algebraMap ℚ K) (Algebra.norm ℚ ((a:K)+b*z)) =
      ∏ i ∈ (range p).erase 0, ((a:K) + b*z^i) := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  rw [Algebra.norm_eq_prod_automorphisms]
  let f := galEquivZMod p K
  apply prod_bij (fun σ _ => (f σ).val.val)
  · intro σ _
    exact mem_erase.mpr ⟨(ZMod.val_ne_zero _).mpr (f σ).ne_zero,mem_range.mpr (ZMod.val_lt _)⟩
  · intro i _ j _ h
    exact f.injective (Units.ext (ZMod.val_injective _ h))
  · intro i hi
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    have e : (i:ZMod p).val=i := ZMod.val_natCast_of_lt (mem_range.mp mem)
    let u : (ZMod p)ˣ := Units.mk0 (i:ZMod p) ((ZMod.val_ne_zero _).mp (by rw [e]; exact ne))
    refine ⟨f.symm u,mem_univ _,?_⟩
    rw [f.apply_symm_apply]
    exact e
  · intro σ _
    rw [map_add,map_mul,map_intCast,map_intCast,galEquivZMod_apply_of_pow_eq p K _ hz.pow_eq_one]

/-- The missing zero index supplies the factor a+b, without dividing by the sum. -/
theorem identity (op : Odd p) (a b : ℤ) :
    (a+b) * Algebra.intNorm ℤ Ω (quadratic hz a b) = a^p+b^p := by
  rw [quadratic_norm,Algebra.intNorm_intNorm]
  apply (FaithfulSMul.algebraMap_injective ℤ K)
  rw [map_mul,IsScalarTower.algebraMap_apply ℤ ℚ K (Algebra.intNorm _ _ _),
      Algebra.algebraMap_intNorm (L:=K)]
  change (algebraMap ℤ K) (a+b) * (algebraMap ℚ K) (Algebra.norm ℚ ((a:K)+b*z)) = _
  rw [product hz]
  have e := congrArg (Polynomial.eval (a:K))
    (X_pow_sub_C_eq_prod hz hp.out.pos (α:=-(b:K)) rfl)
  simp only [eval_sub,eval_pow,eval_X,eval_C,eval_prod,op.neg_pow,mul_neg,sub_neg_eq_add,
    mul_comm _ (b:K)] at e
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hp.out.pos),pow_zero,mul_one] at e
  simpa using e.symm

theorem recover (op : Odd p) (oq : Odd q) {a b u : ℤ} {Y : Ω}
    (hab : IsCoprime a b) (hs : a+b=u^q) (ne : a+b≠0)
    (eq : quadratic hz a b=η*Y^q) :
    ∃ c : ℤ, Int.gcd (Int.gcd a b) c=1 ∧ a^p+b^p=c^q ∧ c≠0 := by
  let N := Algebra.intNorm ℤ Ω
  have hu := (VariableSlopeSieve.equal_unit hz op).map N
  have fixed : (N η)^q=N η := by
    rcases hu with ⟨v,hv⟩
    rw [←hv]
    rcases Int.units_eq_one_or v with h|h
    · rw [h,Units.val_one,one_pow]
    rw [h,Units.val_neg,Units.val_one,oq.neg_pow,one_pow]
  let c := u * (N η * N Y)
  have sum : a^p+b^p=c^q := by
    rw [←identity hz op a b,eq,hs,map_mul,map_pow]
    change u^q * (N η * N Y ^ q) = (u*(N η*N Y))^q
    rw [mul_pow,mul_pow,fixed]
  refine ⟨c,by simp [Int.isCoprime_iff_gcd_eq_one.mp hab],sum,?_⟩
  intro zero
  rw [zero,zero_pow hq.out.ne_zero] at sum
  have neg : a= -b := op.pow_injective (by
    change a^p=(-b)^p
    rw [op.neg_pow]
    exact eq_neg_of_add_eq_zero_left sum)
  exact ne (by rw [neg,neg_add_cancel])

#print axioms identity
#print axioms recover

end
end Proofs.Beal.VariableOrbitProjectRecover
