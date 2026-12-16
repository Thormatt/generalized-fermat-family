module

public import Proofs.Beal.VariableOrbitSlopeCommon
import all Proofs.Beal.VariableSlope
import all Proofs.Beal.VariableOrbitSweepSlopeLift
import Mathlib.Tactic

/-! # From a common trace root back to the interior columns -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeInterior
open Finset Polynomial VariableCrossBuckets
open VariableOrbitSlopeQuotient (π part)
open VariableOrbitSlopeTrace (active column term piece)
open VariableOrbitSlopeChebyshev (trace)
open VariableOrbitSweepSlopeLift (split)
noncomputable section
set_option maxHeartbeats 1250000

variable {p q i : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "R" => ZMod (q^2)

omit hp in
theorem recover (odd : Odd q) (t : R) (nu : π q t≠0) (hi : i ∈ active p q)
    (eq : (column p q i).eval (trace (π q t))=0) : bucket p q t i=0 := by
  obtain ⟨_,pos,mid,last⟩ := mem_filter.mp hi
  rw [VariableOrbitSlopeResidue.wrap t pos mid last]
  apply VariableSlope.red_zero.mpr
  change π q (∑ n ∈ range (2*q), if n%p=i then part q t n else 0)=0
  rw [map_sum,←mul_zero (π q t * (π q t - (π q t)⁻¹)),←eq,column,eval_finsetSum,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  by_cases e : n%p=i
  · have nn : n≠q := by rintro rfl;exact mid e
    rw [ite_eq_left e,ite_eq_left e,term odd t nu (mem_range.mp hn) nn]
  simp [e]

theorem red_zero (ne : q≠p) (po : Odd p) (t : R) : π q (bucket p q t 0)=0 := by
  rw [split ne po,map_add,map_sub,map_pow,ZMod.pow_card,sub_self,zero_add,map_sum]
  refine sum_eq_zero fun k hk => ?_
  obtain ⟨pos,lt⟩ := mem_Ico.mp hk
  obtain ⟨b,eq⟩ := hq.out.dvd_choose_self (show k≠0 by omega) lt
  unfold VariableOrbitSweepSlopeLift.term
  split_ifs <;> simp [eq]

theorem lift (ne : q≠p) (po : Odd p) (u : Q) :
    ∃ t : R, π q t=u ∧ bucket p q t 0=0 := by
  let x : R := u.val
  let t := x - bucket p q x 0
  have et : π q t=π q x := by
    rw [show t=x-bucket p q x 0 from rfl,map_sub,red_zero ne po,sub_zero]
  refine ⟨t,et.trans (by rw [show x=(u.val:R) from rfl,map_natCast,ZMod.natCast_zmod_val]),?_⟩
  have a := VariableOrbitSweepSlopeLift.difference ne po (t:=t) (u:=x) et
  unfold t at a ⊢
  linear_combination a

#print axioms recover
#print axioms red_zero
#print axioms lift

end
end Proofs.Beal.VariableOrbitSlopeInterior
