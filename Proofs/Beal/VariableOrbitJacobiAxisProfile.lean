module

public import Proofs.Beal.VariableOrbitJacobiAxisPolynomial
public import Proofs.Beal.VariableOrbitRayOddReduced
import Mathlib.Tactic

/-! # The trace of the axis profile by additive Fourier inversion -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisProfile
open Finset
open VariableOrbitRayOrbitSum (phase add mul)
open VariableOrbitRayAxisLaurent (cast_phase)
open VariableOrbitRayWildAxis (delta ray map_delta map_ray)
open VariableOrbitRayAxisOrbit (target traced)
open VariableOrbitJacobiAxisPolynomial (formula squares)
open VariableOrbitRayReduced (table)
open VariableOrbitRayOddConvolution (fourier at_single)
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q

def pulse (q : ℕ) (x y : P) : ZMod q :=
  (if y= -x then 1 else 0) - (if y=x then 1 else 0)

def packet (q : ℕ) (a y : P) : ZMod q :=
  ∑ t ∈ range q, (t:ZMod q)^2*pulse q ((t:P)*a) y

def vector (q d : ℕ) (y : P) : ZMod q :=
  ∑ j ∈ range d, packet q ((q:P)^j) y

theorem neg (y : P) : vector q d (-y)= -vector q d y := by
  simp only [vector,packet,pulse,neg_eq_iff_eq_neg,←sum_neg_distrib,←mul_neg,neg_sub,neg_neg]

theorem origin : vector q d (0:P)=0 := by
  simp [vector,packet,pulse,eq_comm]

variable [Algebra (ZMod q) K]
local notation "ι" => algebraMap (ZMod q) K

theorem wave (hw : w^p=1) (u a : P) (t : ℕ) :
    ∑ y : P, ι (pulse q ((t:P)*a) y)*phase w (u*y) =
    (phase w (u*a))⁻¹^t-(phase w (u*a))^t := by
  have h : phase w (u*a)^p=1 := by rw [phase,pow_right_comm,hw,one_pow]
  have eq : phase w (u*((t:P)*a))=phase w (u*a)^t := by
    rw [mul_comm (t:P),←mul_assoc,mul hw,cast_phase h]
  have e (b : P) : phase w (-b)= (phase w b)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←add hw]
    simp [phase]
  simp only [pulse,map_sub,sub_mul,sum_sub_distrib,
    apply_ite (algebraMap Q K),map_one,map_zero,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true,mul_neg,e,eq,inv_pow]

theorem transform (hw : IsPrimitiveRoot w p) (u a : P) :
    ∑ y : P, ι (packet q a y)*phase w (u*y) = target q (phase w (u*a)) := by
  have : CharP K q := charP_of_injective_ringHom (algebraMap Q K).injective q
  have nz : phase w (u*a)≠0 := pow_ne_zero _ (hw.ne_zero hp.out.ne_zero)
  rw [formula _ nz,squares,squares,←sum_sub_distrib]
  simp only [packet,map_sum,sum_mul,map_mul,map_pow,map_natCast,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [←mul_sum,wave hw.pow_eq_one,mul_sub]

variable [Finite K]
local notation "D" => Module.finrank (ZMod q) K

theorem trace (hw : IsPrimitiveRoot w p) (u : P) :
    ∑ y : P, ι (vector q D y)*phase w (u*y) = ι (traced q w u) := by
  have : CharP K q := charP_of_injective_ringHom (algebraMap Q K).injective q
  simp only [vector,map_sum,sum_mul,traced,FiniteField.algebraMap_trace_eq_sum_pow,Nat.card_zmod]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have step : phase w (u*(q:P)^j) = (phase w u)^(q^j) := by
    rw [mul hw.pow_eq_one,←Nat.cast_pow,cast_phase]
    rw [phase,pow_right_comm,hw.pow_eq_one,one_pow]
  rw [transform hw,step,←iterateFrobenius_def,←iterateFrobenius_def,target,target,
    map_mul,map_pow,map_delta,map_ray]

theorem iff_zero (hw : IsPrimitiveRoot w p) (ne : p≠q) :
    (∀ i : P, traced q w i=0) ↔ ∀ y : P, vector q D y=0 := by
  constructor
  · intro empty
    have e : table (vector q D : P → Q)=0 := by
      apply VariableOrbitRayOddReduced.injective hw ne
      intro b
      simp only [table,map_sum,at_single,trace hw b,empty,map_zero]
    intro i
    have h := congrArg (fun z : MonoidAlgebra Q P => z.coeff i) e
    simpa [table,MonoidAlgebra.coeff_single,Finsupp.single_apply] using h
  · intro empty i
    apply (map_eq_zero_iff _ (algebraMap Q K).injective).mp
    rw [←trace hw]
    simp only [empty,map_zero,zero_mul,sum_const_zero]

#print axioms neg
#print axioms origin
#print axioms wave
#print axioms transform
#print axioms trace
#print axioms iff_zero
end
end Proofs.Beal.VariableOrbitJacobiAxisProfile
