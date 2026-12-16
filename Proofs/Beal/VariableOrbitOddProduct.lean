module

public import Proofs.Beal.VariableOrbitOddTwist
public import Proofs.Beal.VariableOrbitOddExpansion
import all Proofs.Beal.VariableFrobenius
import Mathlib.Tactic

/-! # The integral Frobenius congruence for a product of conjugate quotients -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddProduct
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial Finset NumberField
open VariableOrbitOddSlopeDegree (part)
open VariableOrbitRayQuotientAction renaming X → ratio
open VariableFrobenius (denominator_coprime integral_cross sigma sigma_gen)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z p) (lt : q < p)

def side (t : 𝓞 K) (S : Finset ℕ) (e : ℕ → ℕ) (a b : ℤ) :=
  ∏ i ∈ S, ((a:𝓞 K)+b*t^i)^(e i)

omit [CharZero K] [IsCyclotomicExtension {p} ℚ K] in
theorem cast (S : Finset ℕ) (e : ℕ → ℕ) (a b : ℤ) :
    (side hz.toInteger S e a b : K) = ∏ i ∈ S, ((a:K)+b*z^i)^(e i) := by
  change algebraMap (𝓞 K) K (side hz.toInteger S e a b) = _
  simp only [side,map_prod,map_pow,map_add,map_mul,map_intCast]
  rfl

include hz lt
private theorem part_product (S : Finset ℕ) (e : ℕ → ℕ) (a b : ℤ) :
    (side hz.toInteger S e a b)^q * sigma hz lt (side hz.toInteger S e b a) =
    ∏ i ∈ S, (aeval (hz.toInteger^i) (part q a b))^(e i) := by
  simp only [side,← prod_pow,map_prod,map_pow,map_add,map_intCast,map_mul,sigma_gen,
    ←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [part,map_pow,map_add,map_mul,aeval_C,aeval_X,algebraMap_int_eq,Int.coe_castRingHom,
    mul_pow]
  rw [pow_right_comm _ (e i) q,pow_right_comm hz.toInteger q i]

theorem coprime_part {a b : ℤ} (hab : IsCoprime a b) {i : ℕ} (hi : i.Coprime p) :
    IsCoprime (q:𝓞 K) (aeval (hz.toInteger^i) (part q b a)) := by
  simp only [part,map_pow,map_mul,map_add,aeval_C,aeval_X,algebraMap_int_eq,Int.coe_castRingHom]
  refine (denominator_coprime (hz.pow_of_coprime i hi) lt hab).pow_right.mul_right ?_
  rw [←pow_mul]
  exact denominator_coprime (hz.pow_of_coprime (i*q)
    (hi.mul_left ((Nat.coprime_primes hq.out hp.out).mpr lt.ne))) lt hab.symm

theorem relation {a b : ℤ} (hab : IsCoprime a b) (S : Finset ℕ) (e : ℕ → ℕ)
    (hi : ∀ i ∈ S, i.Coprime p)
    (rep : ∃ y : K, (∏ i ∈ S, (ratio a b (z^i))^(e i)) = y^q) :
    (q:𝓞 K)^2 ∣ (∏ i ∈ S, (aeval (hz.toInteger^i) (part q a b))^(e i)) -
      ∏ i ∈ S, (aeval (hz.toInteger^i) (part q b a))^(e i) := by
  rw [←part_product hz lt,←part_product hz lt]
  apply integral_cross hz lt
  · exact VariableOrbitOddExpansion.coprime_prod S (fun i => b+a*hz.toInteger^i) e
      fun i h => denominator_coprime (hz.pow_of_coprime i (hi i h)) lt hab
  rw [cast,cast]
  simpa only [ratio,div_pow,prod_div_distrib] using rep

#print axioms cast
#print axioms coprime_part
#print axioms relation

end
end Proofs.Beal.VariableOrbitOddProduct
