module

public import Proofs.Beal.VariableOrbitShiftTangent
public import Proofs.Beal.VariableOrbitRayOddConvolution
import Mathlib.Tactic

/-! # Frequencies of the shifted trace

Use q times the displayed frequency so that the shifted exponents
and the q-th power in the tangent use the same root.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftTransform
open Finset
open VariableOrbitRayOrbitSum (phase add)
open VariableOrbitRayAxisOrbit (target away)
open VariableOrbitRayWildAxis (map_delta map_ray)
open VariableOrbitShiftTangent (traced)
open VariableOrbitRayOddConvolution (orthogonal)
noncomputable section
set_option maxHeartbeats 1100000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {K : Type*} [Field K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q

theorem phase_pow (hw : w^p=1) (u : P) (j : ℕ) :
    phase w u ^ j = phase w (u * (j:P)) := by
  rw [phase,←pow_mul,phase,ZMod.val_mul,ZMod.val_natCast,Nat.mul_mod_mod]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _).symm hw

variable [Finite K] [Algebra (ZMod q) K]
local notation "D" => Module.finrank Q K
local notation "ι" => algebraMap Q K

def freq (q : ℕ) [Fact q.Prime] [Algebra (ZMod q) K] (w : K) (u : P) : K :=
  ∑ b : P, algebraMap (ZMod q) K (traced q w b 1) * phase w (b*(-((q:P)*u)))

theorem expansion (hw : IsPrimitiveRoot w p) (b : P) :
    ι (traced q w b 1) = ∑ j ∈ range D,
      (phase w (b*((q:P)*(q:P)^j)) + phase w (b*(-((q:P)*(q:P)^j)))) *
        target q (phase w ((q:P)^j)) := by
  have : CharP K q := charP_of_injective_ringHom (algebraMap Q K).injective q
  have one : phase w (1:P) = w := by rw [phase,ZMod.val_one,pow_one]
  rw [traced,one,FiniteField.algebraMap_trace_eq_sum_pow,Nat.card_zmod]
  refine sum_congr rfl fun j _ => ?_
  have pow : w^(q^j) = phase w ((q:P)^j) := by
    simpa only [one,one_mul,Nat.cast_pow] using phase_pow hw.pow_eq_one 1 (q^j)
  rw [← iterateFrobenius_def]
  simp only [map_mul,map_add,target,map_pow,map_delta,map_ray]
  simp only [iterateFrobenius_def,pow,phase_pow hw.pow_eq_one,Nat.cast_pow,
    neg_mul,mul_neg,mul_assoc,mul_comm ((q:P)^j) (q:P)]

omit [Finite K] in
private theorem sum_phase (hw : IsPrimitiveRoot w p) (r u : P) :
    (∑ b : P, phase w (b*((q:P)*r))*phase w (b*(-((q:P)*u)))) =
      if r=u then (p:K) else 0 := by
  simp only [←add hw.pow_eq_one,←mul_add,←sub_eq_add_neg,←mul_sub]
  rw [orthogonal hw]
  simp only [mul_eq_zero,away (q:=q) hw,false_or,sub_eq_zero]

theorem formula (hw : IsPrimitiveRoot w p) (u : P) :
    freq q w u = ∑ j ∈ range D,
      ((if (q:P)^j=u then (p:K) else 0) + (if -((q:P)^j)=u then (p:K) else 0)) *
        target q (phase w ((q:P)^j)) := by
  simp only [freq,expansion hw,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_right_comm (_ + _) (target q _),←sum_mul,add_mul,sum_add_distrib,
    ←mul_neg (q:P) ((q:P)^j),sum_phase hw]
  rw [add_mul]

#print axioms formula
end
end Proofs.Beal.VariableOrbitShiftTransform
