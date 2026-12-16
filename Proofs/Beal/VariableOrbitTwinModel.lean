module

public import Proofs.Beal.VariableOrbitTwinCross
public import Proofs.Beal.VariableOrbitRankInfinityDepth
public import Proofs.Beal.VariableOrbitRankInfinitySign
import all Proofs.Beal.VariableRealFactor
import Mathlib.Tactic

/-! # Coordinate identities and conjugation on a common curve for the two triples -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinModel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitRankProduct (Y r)
open VariableOrbitRankInfinityDepth (exact_pair displacement shift)
open VariableOrbitRankInfinityPoint (scale ref ordinate beta)
open VariableOrbitTwinPoles
open VariableOrbitTwinCross (C_inv)
variable {K : Type*} [Field K] {p q g : ℕ} [hp : Fact p.Prime]
  {z D S N e u : K}

def lead (D S N : K) (o : Bool) (z : K) := N*V o z/Y D S (l o z)

def tangent (D N : K) (o : Bool) (z : K) :=
  N / D * (2*C z-1) / scale (C z) * V o z

theorem factor (hz : IsPrimitiveRoot z p) (big : 7 ≤ p) (o : Bool) (g : ℕ)
    (div : S=e*N) (nz : Y D S (l o z)≠0)
    (pow : u^q=Y D S (j o z)*Y D S (k o z)/(Y D S (l o z))^2) :
    u^q=1-scale (C z)*e*displacement (C z) e (lead D S N o z) ∧
    ordinate g (C z) (Y D S (j o z)) (Y D S (l o z)) =
      ref g (C z)*(1-2*shift (C z) e (lead D S N o z)) := by
  have sd : scale (C z) ≠ 0 := div_ne_zero
    (neg_ne_zero.mpr (pow_ne_zero _ (VariableOrbitTwinCross.unit hz big)))
    (mul_ne_zero (VariableOrbitTwinCross.ne hz big) (VariableOrbitTwinCross.complement hz big))
  refine exact_pair nz sd (VariableOrbitTwinCross.unit hz big)
    (interpolate hz big o D S) ?_ pow _
  rw [div,lead,V]
  unfold Y
  ring

theorem neg (hz : IsPrimitiveRoot z p) (big : 7 ≤ p) (o : Bool) (D N : K) :
    tangent D N o z⁻¹ = -tangent D N o z := by
  obtain ⟨hj,hk,_⟩ := labels hz big o
  have a : j o z⁻¹=(j o z)⁻¹ := by cases o <;> simp [j]
  have b : k o z⁻¹=(k o z)⁻¹ := by cases o <;> simp [k]
  rw [tangent,tangent,C_inv hz big,V,V,a,b,
    VariableOrbitRankProduct.invert _ (hj.ne_zero hp.out.ne_zero),
    VariableOrbitRankProduct.invert _ (hk.ne_zero hp.out.ne_zero)]
  ring

variable {B : Type*} [Field B] [NumberField B] [IsCMField B]
  {a b : ℤ} {v y : B}
local notation "c" => IsCMField.complexConj B
local notation "D₀" => ((a:B)-b)
local notation "S₀" => ((a:B)+b)

theorem conjugate (hv : IsPrimitiveRoot v p) (o : Bool) (g : ℕ)
    (nz : Y D₀ S₀ (l o v)≠0)
    (pow : y^q=Y D₀ S₀ (j o v)*Y D₀ S₀ (k o v)/(Y D₀ S₀ (l o v))^2) :
    Y D₀ S₀ (l o v⁻¹)≠0 ∧
    (c y)^q=Y D₀ S₀ (j o v⁻¹)*Y D₀ S₀ (k o v⁻¹)/(Y D₀ S₀ (l o v⁻¹))^2 ∧
    c (scale (C v)*y)=scale (C v⁻¹)*c y ∧
    c (scale (C v))=scale (C v⁻¹) ∧ c (ref g (C v))=ref g (C v⁻¹) ∧
    c (ordinate g (C v) (Y D₀ S₀ (j o v)) (Y D₀ S₀ (l o v)))=
      ordinate g (C v⁻¹) (Y D₀ S₀ (j o v⁻¹)) (Y D₀ S₀ (l o v⁻¹)) := by
  have e := VariableRealFactor.conj_root hv
  have f := congrArg (c) pow
  have h := (map_ne_zero (c)).mpr nz
  simp only [Y,j,k,l,r,map_pow,map_mul,map_add,map_intCast,map_sub,map_div₀,
    map_inv₀,e,map_one,apply_ite (c)] at f h
  refine ⟨h,f,?_⟩
  simp only [Y,j,l,r,scale,C,ref,ordinate,beta,VariableOrbitRankInfinityPoint.ratio,
    map_pow,map_mul,map_add,map_neg,map_intCast,map_sub,map_div₀,map_inv₀,map_ofNat,e,map_one,
    apply_ite (c),and_self]

#print axioms factor
#print axioms neg
#print axioms conjugate

end
end Proofs.Beal.VariableOrbitTwinModel
