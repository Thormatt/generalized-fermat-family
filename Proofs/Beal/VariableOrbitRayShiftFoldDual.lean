module

public import Proofs.Beal.VariableOrbitRayUnitFold
public import Proofs.Beal.VariableOrbitRayShiftFourier
import all Proofs.Beal.VariableFoldedMatrix
import all Proofs.Beal.VariableMatrix
import Mathlib.Tactic

/-! # The Witt branch digit and the real circular digit vector -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftFoldDual
open scoped Fin.CommRing
open Finset VariableWitt VariableFoldedMatrix
open VariableOrbitRayShiftDigit VariableOrbitRayShiftDouble
open VariableOrbitRayShiftFourier VariableOrbitRayUnitFold
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharP K q] [Finite K] {w : K}
    (hw : IsPrimitiveRoot w p) (c : DigitData p q)
local notation "u" => RingEquiv.symm (ZMod.finEquiv p)
local notation "ι" => ZMod.castHom (dvd_refl q) K
local notation "Z" => liftRoot q
local notation "π" => ρ q K

def row (x : K) := ∑ i : Fin p, (c.d i : K)*x^i.val

include hw

theorem formula : d q w = -row c w := by
  have eq := spec (1-Z w)
  have T : WittVector.map (frobenius K q) (Z w) = Z w^q := by
    rw [←liftRoot_pow,liftRoot,liftRoot,WittVector.map_teichmuller]; rfl
  rw [map_sub,map_one,T,digit_formula c (liftRoot_primitive q hw)] at eq
  have a : delta (1-Z w) = -(1-Z w^q)*VariableMatrix.digit c.d (Z w) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q:W q K) ≠ 0)
    rw [←eq]
    ring
  have h : π (1-Z w) ≠ 0 := minus_unit hw
  rw [d_eq,D,a,map_mul,map_neg,map_sub,map_one,map_pow,residue_liftRoot,
    map_sub,map_one,residue_liftRoot,show 1-w^q=(1-w)^q by rw [sub_pow_char, one_pow]]
  rw [map_sub,map_one,residue_liftRoot] at h
  rw [div_eq_iff (pow_ne_zero _ h)]
  simp only [VariableMatrix.digit,row,map_sum,map_mul,map_intCast,map_pow,residue_liftRoot]
  ring

omit [Finite K] in
theorem projection (x : ZMod p) {n : ℕ} (hn : (n:ZMod p) ≠ 0) :
    project w p (u x⁻¹).val (fun z => row c (z^n)) =
      (p:K)*ι (vector c ((n:ZMod p)*x)) := by
  have A (i : Fin p) :
      (n*i.val)%p=(u x⁻¹).val ↔ i=u ((n:ZMod p)*x)⁻¹ := by
    rw [←show ((n:Fin p)*i).val=n*i.val%p by rw [Fin.val_mul,Fin.val_natCast,Nat.mod_mul_mod],
      Fin.val_inj]
    rw [←(ZMod.finEquiv p).injective.eq_iff,←(ZMod.finEquiv p).injective.eq_iff
      (a:=i)]
    rw [map_mul,map_natCast,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,
      mul_inv,←(mul_right_injective₀ hn).eq_iff (a:=(ZMod.finEquiv p) i), mul_inv_cancel_left₀ hn]
  change project w p (u x⁻¹).val (fun z => ∑ i : Fin p, (c.d i : K)*(z^n)^i.val) = _
  simp_rw [←pow_mul]
  refine (project_value (s:=univ) (a:=fun i : Fin p => (c.d i:K)) (e:=fun i => n*i.val) hw
    hp.out.pos (u x⁻¹).isLt).trans ?_
  simp only [coeff,A,sum_ite_eq',mem_univ,↓reduceIte,vector,map_intCast]

#print axioms formula
#print axioms projection

end
end Proofs.Beal.VariableOrbitRayShiftFoldDual
