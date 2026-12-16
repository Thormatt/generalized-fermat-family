module

public import Proofs.Beal.VariableOrbitRaySevenTrace
public import Proofs.Beal.VariableOrbitRayBranch
import Mathlib.Tactic

/-! # The three branch tangents at cubic seventh-root places

For every branch the trace equals the split branch scale times G,
with one extra factor on the axis determined by the Frobenius class.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySevenBranch
open VariableCusp (Branch infinityTarget)
open VariableWitt (ρ)
open VariableWittDisk (value)
open VariableAwayFields (Range)
open VariableSplitSamples (transport)
open VariableSplitWitt (disk origin residue_gamma)
open VariableOrbitRayWildAxis (ray delta)
open VariableOrbitRaySevenTrace (G)
open VariableOrbitRayBranch (scale scale_ne)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {K : Type*} [Field K] {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    [Finite K] [CharP K q] {w : K}
    (h : Range p q) (br : Branch) (odd : Odd q) (hw : IsPrimitiveRoot w p)

/-- The actual transported first moment at the Witt disk. The target
uses the q-th power of the tame root, while its center uses w itself. -/
def target : K :=
  transport (ρ q _ (disk h br odd hw).γ)
    (br.target (q/2) (delta (w^q)) (ρ q _ (origin p q br w))) 0

def core (q : ℕ) (br : Branch) (w : K) :=
  match br with
  | .axis => delta w^(q-1)*ray w
  | _ => ray w

def coeff (q : ℕ) (br : Branch) : ZMod q :=
  match br with
  | .axis => if q%7=2 then 3 else 4
  | _ => 1

variable [Algebra (ZMod q) K]

theorem formula :
    target h br odd hw = algebraMap (ZMod q) K (scale p q br)*core q br w := by
  have e : ρ q _ (origin p q br w)= -(value p q br w)^2 := by
    change ρ q _ (-((disk h br odd hw).γ)^2)=_
    rw [map_neg,map_pow,residue_gamma]
  rw [target,residue_gamma,e]
  cases br with
  | axis =>
    have t := VariableOrbitRayWildAxis.formula odd hw hp.out.one_lt 0
      (VariableOrbitRayBranch.positive q)
    simpa only [Branch.target,pow_zero,mul_one,scale,core,map_ofNat,mul_assoc] using t
  | unramified =>
    simp only [Branch.target,transport,infinityTarget,ite_true,mul_zero,zero_add,
      pow_one,mul_one,value,Branch.scale,scale,ray,core,map_div₀,map_pow,map_natCast,map_ofNat]
  | ramified =>
    have r : (2:K)^(q-1)*(p:K)^(q-1)=1 := by
      have eq : (2:ZMod q)^(q-1)*(p:ZMod q)^(q-1)=1 := by
        rw [ZMod.pow_card_sub_one_eq_one (VariableOrbitRayAxis.two odd),
          ZMod.pow_card_sub_one_eq_one (VariableOrbitRayBranch.conductor h),one_mul]
      simpa only [map_mul,map_pow,map_ofNat,map_natCast,map_one] using
        congrArg (algebraMap (ZMod q) K) eq
    simp only [Branch.target,transport,infinityTarget,ite_true,mul_zero,zero_add,
      pow_one,mul_one,value,Branch.scale,scale,ray,core,r,map_one]

variable (cls : q%7=2 ∨ q%7=4) (deg : Module.finrank (ZMod q) K=3)

include cls odd in
theorem coeff_ne : coeff q br ≠ 0 := by
  have gt : 4<q := by obtain ⟨n,e⟩ := odd;rcases cls with c|c <;> omega
  have e {n : ℕ} (hn : 0<n) (le : n≤4) : (n:ZMod q)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn (by omega)
  have n3 : (3:ZMod q)≠0 := by exact_mod_cast e (n:=3) (by decide) (by decide)
  have n4 : (4:ZMod q)≠0 := by exact_mod_cast e (n:=4) (by decide) (by decide)
  cases br <;> simp [coeff,n3,n4,ite_eq_iff']

include cls deg in
theorem trace_core (h7 : IsPrimitiveRoot w 7) :
    algebraMap (ZMod q) K (Algebra.trace (ZMod q) K (core q br w)) =
      algebraMap (ZMod q) K (coeff q br)*G w := by
  cases br with
  | axis =>
    rw [core,coeff,VariableOrbitRaySevenTrace.axis deg cls h7]
    split <;> rw [map_ofNat]
  | unramified | ramified =>
    simp [core,coeff,VariableOrbitRaySevenTrace.basic deg cls h7]

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
variable (r : Range 7 q) (h7 : IsPrimitiveRoot w 7)

include cls deg in
theorem trace :
    algebraMap (ZMod q) K (Algebra.trace (ZMod q) K (target r br odd h7)) =
      algebraMap (ZMod q) K (scale 7 q br*coeff q br)*G w := by
  rw [formula,←Algebra.smul_def,map_smul,smul_eq_mul,map_mul,trace_core br cls deg h7,
    map_mul,mul_assoc]

include cls deg in
theorem trace_ne : Algebra.trace (ZMod q) K (target r br odd h7) ≠ 0 := by
  apply (map_ne_zero (algebraMap (ZMod q) K)).mp
  rw [trace br odd cls deg r h7]
  exact mul_ne_zero ((map_ne_zero _).mpr (mul_ne_zero
    (scale_ne r br odd) (coeff_ne br odd cls))) (VariableOrbitRaySevenTrace.nonzero h7)

#print axioms formula
#print axioms trace
#print axioms trace_ne

end
end Proofs.Beal.VariableOrbitRaySevenBranch
