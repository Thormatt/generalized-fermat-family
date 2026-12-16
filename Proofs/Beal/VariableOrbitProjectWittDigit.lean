module

public import Proofs.Beal.VariableOrbitProjectComplete
public import Proofs.Beal.VariableOrbitProjectSignal
public import Proofs.Beal.VariableOrbitProjectDepth
import Mathlib.Tactic

/-! # Nonconstant leading residue at an arbitrary nonsplit Witt embedding -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectWittDigit
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6000

open VariableAmbient VariableWitt VariableIntegral VariableOrbitProjectOrder
  VariableOrbitProjectComplete VariableOrbitProjectResidue
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [CharP K q] {w : K} {D S : ℤ}
local notation "O" => order q K
local notation "L" => T q K
local notation "ι" => algebraMap O L
local notation "r₀" => red q K

theorem unit {a : O} (nz : r₀ a ≠ 0) : IsUnit a := by
  obtain ⟨v,hv⟩ := surj q K (r₀ a)⁻¹
  have h : IsUnit (a*v) :=
    VariableOrbitProjectSignal.unit (red:=r₀) (by rw [map_mul,hv,mul_inv_cancel₀ nz])
  exact isUnit_of_dvd_unit (dvd_mul_right _ _) h

omit [Finite K] [CharP K q] in
theorem moved (hw : IsPrimitiveRoot w p) (deg : 1 < orderOf (q:ZMod p)) :
    w^q≠w := by
  intro e
  have h : w^(q-1)=1 := by
    apply mul_right_cancel₀ (hw.ne_zero hp.out.ne_zero)
    rw [←pow_succ,Nat.sub_add_cancel hq.out.pos,e,one_mul]
  have hpq := hw.dvd_of_pow_eq_one _ h
  have eq : (q:ZMod p) = 1 := by
    rw [←sub_eq_zero,←Nat.cast_one,←Nat.cast_sub hq.out.pos,ZMod.natCast_eq_zero_iff]
    exact hpq
  rw [eq,orderOf_one] at deg
  exact lt_irrefl _ deg

omit hp hq [Finite K] [CharP K q] in
theorem plus {K : Type*} [Field K] {w : K} (big : 2<p) (hw : IsPrimitiveRoot w p) :
    1+w≠0 := by
  intro e
  have sq : w^2=1 := by rw [eq_neg_of_add_eq_zero_right e,neg_sq,one_pow]
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) big) (hw.dvd_of_pow_eq_one _ sq)

theorem leading (big : 2<p) (large : 2<q) (hw : IsPrimitiveRoot w p)
    (deg : 1 < orderOf (q:ZMod p)) (nd : ¬ (q:ℤ) ∣ D) (ns : ¬ (q:ℤ) ∣ S) :
    ∃ v : O, ι v=(D:L)/S*((1-Z q w)/(1+Z q w)) ∧ r₀ v≠r₀ v ^ q := by
  have ds : (S:K)≠0 := mt (CharP.intCast_eq_zero_iff K q S).mp ns
  have dd : (D:K)≠0 := mt (CharP.intCast_eq_zero_iff K q D).mp nd
  have add := plus big hw
  have h : r₀ ((S:O)*(1+zOrder q w))≠0 := by
    rw [map_mul,map_intCast,map_add,map_one,red_z]
    exact mul_ne_zero ds add
  obtain ⟨v,hv⟩ := ((unit h).dvd : (S:O)*(1+zOrder q w) ∣ (D:O)*(1-zOrder q w))
  have res : r₀ v=(D:K)/S*((1-w)/(1+w)) := by
    have e := congrArg r₀ hv
    simp only [map_mul,map_intCast,map_sub,map_one,map_add,red_z] at e
    rw [div_mul_div_comm,eq_div_iff (mul_ne_zero ds add),mul_comm,←e]
  refine ⟨v,?_,?_⟩
  · have nz : ι ((S:O)*(1+zOrder q w)) ≠ 0 := ((unit h).map ι).ne_zero
    have e := congrArg ι hv
    have z : ι (zOrder q w)=Z q w := rfl
    simp only [map_mul,map_intCast,map_sub,map_one,map_add,z] at e nz
    rw [div_mul_div_comm,eq_div_iff nz,mul_comm,←e]
  have two : (2:K)≠0 := by
    exact_mod_cast mt (CharP.cast_eq_zero_iff K q 2).mp (Nat.not_dvd_of_pos_of_lt (by decide) large)
  have fixed : ((D:K)/S)^q=(D:K)/S := by
    change frobenius K q ((D:K)/S) = _
    rw [map_div₀,map_intCast,map_intCast]
  rw [res]
  exact VariableOrbitProjectFrob.moved two (div_ne_zero dd ds) fixed add (moved hw deg)

#print axioms moved
#print axioms leading

end
end Proofs.Beal.VariableOrbitProjectWittDigit
