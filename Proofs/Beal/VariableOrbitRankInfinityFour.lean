module

public import Proofs.Beal.VariableOrbitRankInfinitySupport
import Mathlib.Tactic

/-! # All four permutations give global points on the same curve with one reference -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityFour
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

open NumberField
open VariableOrbitRankInfinityPower (Data)
open VariableOrbitRankInfinityRatios (paired)
variable [NumberField K] [IsCyclotomicExtension {p} ℚ K] {a b : ℤ}
  (hz : IsPrimitiveRoot z p) (data : Data p q a b z) (hg : 2*g+1=q)
local notation "D₀" => ((a:K)-b)
local notation "S₀" => ((a:K)+b)

def Point (g q : ℕ) (D S C x j k l : K) : Prop :=
  let U := Z D S x j
  let V := Z D S x k
  let W := Z D S x l
  U≠0 ∧ V≠0 ∧ W≠0 ∧ ∃ v : K, v≠0 ∧ v^q=U*V/W^2 ∧
    (ordinate g C U W)^2 - (beta g C)^2 = (scale C * v)^q

def Four (g q : ℕ) (D S C x j k l : K) : Prop :=
  scale C≠0 ∧ beta g C≠0 ∧ ref g C≠0 ∧
    ref g C=beta g C*(2*C-1) ∧ (ref g C)^2-(beta g C)^2=(scale C)^q ∧
    Point g q D S C x j k l ∧ Point g q D S C j x l k ∧
    Point g q D S C k l x j ∧ Point g q D S C l k j x

omit [NumberField K] [IsCyclotomicExtension {p} ℚ K] in
theorem good {C : K} (e : C=cross (δ x) (δ j) (δ k) (δ l))
    (ja : δ j≠δ x) (ka : δ k≠δ x) (la : δ l≠δ x)
    (jk : δ j≠δ k) (jl : δ j≠δ l) (lk : δ l≠δ k) : C≠0 ∧ 1-C≠0 := by
  rw [e,VariableOrbitRankCross.complement _ _ _ _ jk la]
  have den := mul_ne_zero (sub_ne_zero.mpr jk) (sub_ne_zero.mpr la)
  exact ⟨div_ne_zero (mul_ne_zero (sub_ne_zero.mpr lk) (sub_ne_zero.mpr ja)) den,
    div_ne_zero (mul_ne_zero (sub_ne_zero.mpr jl) (sub_ne_zero.mpr ka)) den⟩

include hz data hg

theorem one (big : 2<p) {C : K} (e : C=cross (δ x) (δ j) (δ k) (δ l))
    (t : 2*C-1≠0) (xx : IsPrimitiveRoot x p) (jj : IsPrimitiveRoot j p)
    (kk : IsPrimitiveRoot k p) (ll : IsPrimitiveRoot l p)
    (ja : δ j≠δ x) (ka : δ k≠δ x) (la : δ l≠δ x)
    (jk : δ j≠δ k) (jl : δ j≠δ l) (lk : δ l≠δ k) :
    Point g q D₀ S₀ C x j k l := by
  have sqr : x^2≠1 := fun h => big.not_ge
    (Nat.le_of_dvd (by decide : 0<2) ((xx.pow_eq_one_iff_dvd _).mp h))
  have two : (2:K)≠0 := by norm_num
  obtain ⟨c,d⟩ := good e ja ka la jk jl lk
  obtain ⟨u,v,w,r,pow⟩ := paired hz data xx.pow_eq_one jj.pow_eq_one kk.pow_eq_one
    ll.pow_eq_one ja ka la
  have nz : r≠0 := by
    intro h
    rw [h,zero_pow (by omega : q≠0)] at pow
    exact div_ne_zero (mul_ne_zero u v) (pow_ne_zero _ w) pow.symm
  refine ⟨u,v,w,r,nz,pow,VariableOrbitRankInfinityPoint.point hg two c d t ?_ w pow⟩
  rw [e]
  exact VariableOrbitRankProduct.interpolate _ _ _ _ _ _ (xx.ne_zero hp.out.ne_zero)
    (jj.ne_zero hp.out.ne_zero) (kk.ne_zero hp.out.ne_zero) (ll.ne_zero hp.out.ne_zero) ja ka la jk sqr two

theorem all (big : 2<p) {C : K} (e : C=cross (δ x) (δ j) (δ k) (δ l))
    (t : 2*C-1≠0) (xx : IsPrimitiveRoot x p) (jj : IsPrimitiveRoot j p)
    (kk : IsPrimitiveRoot k p) (ll : IsPrimitiveRoot l p)
    (ja : δ j≠δ x) (ka : δ k≠δ x) (la : δ l≠δ x)
    (jk : δ j≠δ k) (jl : δ j≠δ l) (lk : δ l≠δ k) :
    Four g q D₀ S₀ C x j k l := by
  have two : (2:K)≠0 := by norm_num
  obtain ⟨c,d⟩ := good e ja ka la jk jl lk
  obtain ⟨ns,nb,nr⟩ := VariableOrbitRankInfinityPoint.nz two c d t g
  obtain ⟨f,bp⟩ := VariableOrbitRankInfinityPoint.reference hg two c d t
  obtain ⟨a₁,a₂,a₃⟩ := VariableOrbitRankCross.klein (δ x) (δ j) (δ k) (δ l)
  exact ⟨ns,nb,nr,f,bp,
    one hz data hg big e t xx jj kk ll ja ka la jk jl lk,
    one hz data hg big (e.trans a₁.symm) t jj xx ll kk ja.symm jl.symm jk.symm la.symm ka.symm lk.symm,
    one hz data hg big (e.trans a₂.symm) t kk ll xx jj lk ka.symm jk la jl.symm ja,
    one hz data hg big (e.trans a₃.symm) t ll kk jj xx lk.symm jl la.symm jk.symm ka ja.symm⟩

#print axioms all

end
end Proofs.Beal.VariableOrbitRankInfinityFour
