module

public import Proofs.Beal.VariableOrbitProjectRecover
import Mathlib.Tactic

/-! # Recover the integer perfect power after a ramified scaling -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectScaled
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

theorem scale (p k : ℕ) (K : Type*) [hp : Fact p.Prime] [Field K] [NumberField K]
    [IsCMField K] [IsCyclotomicExtension {p} ℚ K] :
    Algebra.intNorm ℤ (O K) ((p:O K)^(2*k)) = (p:ℤ)^((p-1)*k) := by
  have hd := Module.finrank_mul_finrank ℚ (F K) K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two (F K) K,
    IsCyclotomicExtension.Rat.finrank p K,Nat.totient_prime hp.out] at hd
  rw [Algebra.intNorm_eq_norm,map_pow,Algebra.norm_natCast,RingOfIntegers.rank,←pow_mul,
    ←mul_assoc,hd]

private theorem descend {m : ℕ} {x v : ℤ} (e : ((p:ℤ)^m)^q*x=v^q) :
    ∃ c : ℤ, x=c^q := by
  have dv : ((p:ℤ)^m)^q ∣ v^q := ⟨x,e.symm⟩
  obtain ⟨c,h⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff hq.out.ne_zero).mp dv
  rw [h,mul_pow] at e
  exact ⟨c,mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero))) e⟩

/-- The exponent equation restores the missing conductor factor in the norm.
This argument accepts any unit multiplier in the quadratic equation. -/
theorem recover (op : Odd p) (oq : Odd q) {k m : ℕ} (idx : (p-1)*k+1=q*m)
    {a b u : ℤ} {Y d : Ω} (hd : IsUnit d)
    (hab : IsCoprime a b) (hs : a+b=(p:ℤ)^(q-1)*u^q) (ne : a+b≠0)
    (eq : (p:Ω)^(2*k)*quadratic hz a b=d*Y^q) :
    ∃ c : ℤ, Int.gcd (Int.gcd a b) c=1 ∧ a^p+b^p=c^q ∧ c≠0 := by
  let N := Algebra.intNorm ℤ Ω
  have fixed : (N d)^q=N d := by
    obtain ⟨v,hv⟩ := hd.map N
    rw [←hv]
    rcases Int.units_eq_one_or v with h|h
    · rw [h,Units.val_one,one_pow]
    rw [h,Units.val_neg,Units.val_one,oq.neg_pow,one_pow]
  have hn : (p:ℤ)^((p-1)*k)*N (quadratic hz a b) = N d * (N Y)^q := by
    have r := congrArg N eq
    rw [map_mul,map_mul,map_pow N Y] at r
    rwa [←scale p k K]
  have powers : ((p:ℤ)^m)^q * (a^p+b^p) = ((p:ℤ)*(u * (N d * N Y)))^q := by
    rw [←pow_mul,mul_comm m q,←idx,pow_succ,←VariableOrbitProjectRecover.identity hz op,hs]
    change (p:ℤ)^((p-1)*k)*p*(_*N (quadratic hz a b)) = _
    calc
      _ = ((p:ℤ)^(q-1)*p) * (u^q * ((p:ℤ)^((p-1)*k) * N (quadratic hz a b))) := by ring
      _ = _ := by
        rw [hn,←pow_succ,Nat.sub_add_cancel hq.out.pos,mul_pow,mul_pow,mul_pow,fixed]
  obtain ⟨c,sum⟩ := descend powers
  refine ⟨c,by simp [Int.isCoprime_iff_gcd_eq_one.mp hab],sum,?_⟩
  intro zero
  rw [zero,zero_pow hq.out.ne_zero] at sum
  have neg : a= -b := op.pow_injective (by
    change a^p=(-b)^p
    rw [op.neg_pow]
    exact eq_neg_of_add_eq_zero_left sum)
  exact ne (by rw [neg,neg_add_cancel])

#print axioms scale
#print axioms recover

end
end Proofs.Beal.VariableOrbitProjectScaled
