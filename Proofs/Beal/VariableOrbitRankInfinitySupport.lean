module

public import Proofs.Beal.VariableOrbitRankInfinityPoint
public import Proofs.Beal.VariableOrbitRankInfinityRatios
public import Proofs.Beal.VariableOrbitUnitLocal
import Mathlib.Tactic

/-! # The cross ratio and its complement are units even over the conductor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinitySupport
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankProduct (δ Y Z)
open VariableOrbitRankCross (cross)
variable {K : Type*} [Field K] {g q : ℕ}
set_option maxHeartbeats 1800000
open VariableOrbitRankInfinityRatios (edge)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)
variable {p : ℕ} [hp : Fact p.Prime] {x y z j k l : K}

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (V : Valuation K Γ)

theorem le (hx : IsPrimitiveRoot x p) (hy : y^p=1) : V (1-y) ≤ V (1-x) := by
  obtain ⟨n,_,e⟩ := hx.eq_pow_of_pow_eq_one hy
  have one := VariableOrbitUnitLocal.root V hx
  rw [←e,←mul_neg_geom_sum,map_mul]
  exact mul_le_of_le_one_right zero_le (V.map_sum_le fun _ _ => by simp [one])

theorem same (hz : IsPrimitiveRoot z p) (hy : y^p=1) (ny : y≠1) :
    V (1-y) = V (1-z) := by
  have h : IsPrimitiveRoot y p := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hy ny)
  exact le_antisymm (le V hz hy) (le V h hz.pow_eq_one)

theorem difference (hz : IsPrimitiveRoot z p) (xx : x^p=1) (yy : y^p=1)
    (ne : δ y≠δ x) : V (δ y-δ x) = V (1-z)^2 := by
  have vx : V x=1 := (pow_eq_one_iff_of_nonneg zero_le hp.out.ne_zero).mp
    (by rw [←map_pow,xx,map_one])
  obtain ⟨a,b,c,d⟩ := edge xx yy ne
  have hx : x≠0 := by intro e;rw [e,zero_pow hp.out.ne_zero] at xx;exact zero_ne_one xx
  have hy : y≠0 := by intro e;rw [e,zero_pow hp.out.ne_zero] at yy;exact zero_ne_one yy
  have h := congrArg V (VariableOrbitRankProduct.factor x y hx hy)
  rw [map_mul,map_mul,same V hz a c,same V hz b d,vx,one_mul] at h
  exact h.symm.trans (sq _).symm

theorem units (hz : IsPrimitiveRoot z p) (xx : x^p=1) (jj : j^p=1) (kk : k^p=1) (ll : l^p=1)
    (ja : δ j ≠ δ x) (ka : δ k ≠ δ x) (la : δ l ≠ δ x)
    (jk : δ j ≠ δ k) (jl : δ j ≠ δ l) (lk : δ l ≠ δ k) :
    V (cross (δ x) (δ j) (δ k) (δ l))=1 ∧ V (1-cross (δ x) (δ j) (δ k) (δ l))=1 := by
  have nz := (V.ne_zero_iff.mpr (sub_ne_zero.mpr (hz.ne_one hp.out.one_lt).symm))
  rw [VariableOrbitRankCross.complement _ _ _ _ jk la]
  unfold cross
  simp only [map_div₀,map_mul,difference V hz kk ll lk,difference V hz xx jj ja,
    difference V hz kk jj jk,difference V hz xx ll la,difference V hz ll jj jl,
    difference V hz xx kk ka,div_self (mul_ne_zero (pow_ne_zero 2 nz) (pow_ne_zero 2 nz)),
    and_self]

#print axioms difference
#print axioms units

end
end Proofs.Beal.VariableOrbitRankInfinitySupport
