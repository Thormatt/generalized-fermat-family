module

public import Proofs.Beal.VariableOrbitRayObstruction
public import Proofs.Beal.VariableOrbitRayWildAxis
public import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic

/-! # Fourier transform of a Frobenius orbit of odd weights

The coefficients stay in the prime field. The phases live in a finite
extension containing a primitive p-th root. The orbit sum of the weights
transforms to the trace of the tangent at infinity.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOrbitSum
open Finset
open VariableOrbitRayFourier (residue oddPart to_range)
open VariableOrbitRayWildAxis (ray map_ray)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q

def orbit (q d : ℕ) (i : P) : ZMod q :=
  ∑ h ∈ range d, oddPart q (i / (q:P)^h)

def phase (w : K) (i : P) := w^i.val

theorem add (hw : w^p=1) (x y : P) :
    phase w (x+y)=phase w x*phase w y := by
  rw [phase,phase,phase,ZMod.val_add,←pow_add]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hw

theorem mul (hw : w^p=1) (x y : P) :
    phase w (x*y)=phase (phase w x) y := by
  rw [phase,phase,phase,ZMod.val_mul,←pow_mul]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hw

theorem primitive (hw : IsPrimitiveRoot w p) {x : P} (nx : x≠0) :
    IsPrimitiveRoot (phase w x) p := by
  apply hw.pow_of_coprime
  exact ((ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val];exact isUnit_iff_ne_zero.mpr nx))

theorem vanish (hw : IsPrimitiveRoot w p) : ∑ i ∈ range p, w^i = 0 := by
  exact (mul_eq_zero.mp ((mul_geom_sum w p).trans (sub_eq_zero.mpr hw.pow_eq_one))).resolve_left
    (sub_ne_zero.mpr (hw.ne_one hp.out.one_lt))

private theorem weighted (w : K) (n : ℕ) :
    (w-1)*(∑ i ∈ range n, (i:K)*w^i) = (n:K)*w^n - w*∑ i ∈ range n, w^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,ih,Nat.cast_succ,pow_succ]
    ring

variable [Algebra (ZMod q) K]
local notation "f" => algebraMap (ZMod q) K

theorem transform (hw : IsPrimitiveRoot w p) :
    ∑ x : P, f (residue q x) * phase w x = (p:K)/(w-1) := by
  simp only [residue,map_natCast,phase]
  rw [to_range (p:=p) (fun i => (i:K)*w^i)]
  apply (eq_div_iff (sub_ne_zero.mpr (hw.ne_one hp.out.one_lt))).mpr
  rw [mul_comm,weighted,hw.pow_eq_one,vanish hw,mul_one,mul_zero,sub_zero]

theorem antisymmetric (hw : IsPrimitiveRoot w p) :
    ∑ x : P, f (oddPart q x) * phase w x = -(p:K)*ray w := by
  simp only [oddPart,map_sub,sub_mul,sum_sub_distrib]
  rw [transform hw,← Equiv.sum_comp (Equiv.neg P) (fun x => f (residue q (-x))*phase w x)]
  have rev (x : P) : phase w (-x)=phase (w⁻¹) x := by
    rw [show phase (w⁻¹) x=(w⁻¹)^x.val from rfl,inv_pow]
    exact eq_inv_of_mul_eq_one_left
      (by rw [←show phase w x=w^x.val from rfl,←add hw.pow_eq_one];simp [phase])
  simp only [Equiv.neg_apply,neg_neg,rev]
  rw [transform hw.inv,ray]
  have ne := hw.ne_one hp.out.one_lt
  have nz := hw.ne_zero hp.out.ne_zero
  have no := sub_ne_zero.mpr ne
  have no' := sub_ne_zero.mpr ne.symm
  rw [inv_eq_one_div,div_sub_one nz,div_div_eq_mul_div]
  field_simp
  ring

theorem row (hw : IsPrimitiveRoot w p) (u : P) :
    ∑ i : P, f (oddPart q i) * phase w (u*i) = -(p:K)*ray (phase w u) := by
  by_cases hz : u=0
  · simp [hz,phase,ray,← map_sum,VariableOrbitRayObstruction.odd_sum]
  simp only [mul hw.pow_eq_one u]
  exact antisymmetric (primitive hw hz)

theorem away (lt : p<q) : (q:P)≠0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_prime hq.out]
  exact not_or.mpr ⟨hp.out.ne_one,lt.ne⟩

theorem moved (hw : IsPrimitiveRoot w p) (lt : p<q) (u : P) (h : ℕ) :
    ∑ i : P, f (oddPart q (i/(q:P)^h)) * phase w (u*i) =
      -(p:K)*ray ((phase w u)^(q^h)) := by
  have n := pow_ne_zero h (away lt)
  rw [← Equiv.sum_comp (Equiv.mulRight₀ ((q:P)^h) n)]
  have e : phase w (u*(q:P)^h) = (phase w u)^(q^h) := by
    rw [mul hw.pow_eq_one,phase,← Nat.cast_pow,ZMod.val_natCast]
    exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (by rw [phase,pow_right_comm,
      hw.pow_eq_one,one_pow])
  rw [←e,←row (q:=q) hw]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.mulRight₀_apply,mul_div_cancel_right₀ _ n]
  rw [mul_comm i,mul_assoc]

variable [Finite K]

def traced (q : ℕ) [Fact q.Prime] [Algebra (ZMod q) K] (w : K) (i : P) : ZMod q :=
  Algebra.trace (ZMod q) K (ray (phase w i))

theorem trace_row (hw : IsPrimitiveRoot w p) (lt : p<q) (u : P) :
    ∑ i : P, f (orbit q (Module.finrank Q K) i) * phase w (u*i) =
      -(p:K)* f (traced q w u) := by
  have : CharP K q := charP_of_injective_ringHom (algebraMap Q K).injective q
  simp only [orbit,map_sum,sum_mul,traced,FiniteField.algebraMap_trace_eq_sum_pow,Nat.card_zmod]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [moved hw lt,←iterateFrobenius_def,←iterateFrobenius_def,map_ray]

#print axioms row
#print axioms moved
#print axioms trace_row
end
end Proofs.Beal.VariableOrbitRayOrbitSum
