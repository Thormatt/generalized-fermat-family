module

public import Proofs.Beal.VariableOrbitCMIdealCount
import all Proofs.Beal.VariableOrbitZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-! # From filtered Euler identities to a Dedekind zeta factorization -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMZeta
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Ideal NumberField UniqueFactorizationMonoid Finset DirichletCharacter
open SeventeenIdealCount
open scoped Classical PowerSeries Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048


open VariableOrbitZeta (Character primitiveL)
open VariableOrbitCMIdealCount (degree primesAbove localCoefficient prime_power_count degree_pos)
variable {N : ℕ} [NeZero N]
variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (S : Finset (Character N))

open VariableOrbitZeta (arith primeSeries product_inverse character_hasSum)
private local instance (χ : Character N) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

/-- The local Euler identity for the character set of K at level N. -/
def Factors : Prop := ∀ (p : ℕ) [Fact p.Prime] (T : ℂ),
  (∏ χ ∈ S, (1-χ.primitiveCharacter (p:ZMod χ.conductor)*T)) =
    (1-T^(degree K p))^(primesAbove K p).ncard

private def convSum (S : Finset (Character N)) : ArithmeticFunction ℂ := ∏ χ ∈ S, arith χ

omit [NeZero N] in
private theorem convSum_multiplicative : (convSum S).IsMultiplicative := by
  suffices ∀ s : Finset (Character N), (∏ χ ∈ s, arith χ).IsMultiplicative from this S
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (isMultiplicative_toArithmeticFunction a.primitiveCharacter).mul ih


variable (loc : Factors K S)
include loc
omit [NeZero N] [NumberField K] [IsGalois ℚ K] in
private theorem denominator_series (p : ℕ) [Fact p.Prime] :
    (∏ χ ∈ S, (1-PowerSeries.C (χ.primitiveCharacter p)*PowerSeries.X)) =
      (1-PowerSeries.X^(degree K p) : PowerSeries ℂ)^((primesAbove K p).ncard) := by
  have poly : (∏ χ ∈ S, (1-Polynomial.C (χ.primitiveCharacter p)*Polynomial.X)) =
      (1-Polynomial.X^(degree K p) : Polynomial ℂ)^((primesAbove K p).ncard) := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_prod]
    simpa using loc p x
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R:=ℂ)) poly
  simpa only [map_prod,map_sub,map_mul,map_one,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C,Polynomial.coe_X] using h

omit [NeZero N] in
private theorem local_counts (p k : ℕ) (hp : p.Prime) :
    (convSum S) (p^k) = (localCoefficient K p k : ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  let f := degree K p
  let g := (primesAbove K p).ncard
  have gpos : 0 < g := by
    exact Set.ncard_pos (Algebra.QuasiFinite.finite_primesOver _)
      |>.mpr (Set.nonempty_coe_sort.mp (Ideal.nonempty_primesOver (S:=𝓞 K) _))
  have fn : f ≠ 0 := (degree_pos (K:=K) (p:=p)).ne'
  let expand := PowerSeries.expand (R:=ℂ) f fn
  let B := expand (PowerSeries.invOneSubPow ℂ g).val
  let D : PowerSeries ℂ := (1-PowerSeries.X^f)^g
  have inverse : primeSeries p (convSum S) * D = 1 := by
    simpa only [convSum, denominator_series K S loc, D, f, g] using product_inverse (N:=N) hp S
  have binomial : D*B = 1 := by
    have h := congrArg expand (PowerSeries.invOneSubPow ℂ g).inv_val
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at h
    simpa only [map_mul,map_pow,map_sub,map_one,expand,PowerSeries.expand_X,B,D] using h
  have same : primeSeries p (convSum S) = B := by
    calc
      _ = primeSeries p (convSum S) * (D*B) := by rw [binomial,mul_one]
      _ = B := by rw [←mul_assoc,inverse,one_mul]
  have coeff := congrArg (PowerSeries.coeff k) same
  rw [show PowerSeries.coeff k (primeSeries p (convSum S)) = (convSum S) (p^k) from
    PowerSeries.coeff_mk ..] at coeff
  rw [coeff]
  simp only [B, expand, PowerSeries.coeff_expand,
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℂ g gpos, PowerSeries.coeff_mk,
    localCoefficient]
  change (if f ∣ k then (((g-1+k/f).choose (g-1) : ℕ) : ℂ) else 0) =
    ((if f ∣ k then (g+k/f-1).choose (k/f) else 0 : ℕ):ℂ)
  split_ifs <;> norm_num
  have adjust (a b : ℕ) (ha : 0<a) : a-1+b = a+b-1 := by omega
  rw [Nat.choose_symm_add, adjust g _ gpos]

/-- The actual ideal-counting Dedekind series factors into the
primitive Dirichlet L-functions on the half-plane of absolute convergence. -/
theorem zeta_factorization {s : ℂ} (hs : 1<s.re) :
    dedekindZeta K s = ∏ χ ∈ S,
      @LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s := by
  have identify := zeta_eq_of_prime_powers K (convSum S) (convSum_multiplicative S)
    (fun p k hp => by
      let : Fact p.Prime := ⟨hp⟩
      rw [prime_power_count, local_counts K S loc p k hp]) s
  rw [identify]
  suffices ∀ t : Finset (Character N), LSeriesHasSum (∏ χ ∈ t, arith χ : ArithmeticFunction ℂ) s
      (∏ χ ∈ t, LFunction χ.primitiveCharacter s) from (this S).LSeries_eq
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [prod_empty, ArithmeticFunction.one_eq_delta]
    change HasSum (LSeries.term LSeries.delta s) 1
    exact (hasSum_ite_eq (1:ℕ) (1:ℂ)).congr_fun (LSeries.term_delta s)
  | insert a t ht ih =>
    simp only [prod_insert ht]
    exact ArithmeticFunction.LSeriesHasSum_mul (character_hasSum a hs) ih


#print axioms zeta_factorization

end
end Proofs.Beal.VariableOrbitCMZeta
