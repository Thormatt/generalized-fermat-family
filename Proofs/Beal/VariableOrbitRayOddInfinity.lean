module

public import Proofs.Beal.VariableOrbitRayOddConvolution
import Mathlib.Tactic

/-! # Weighted relations exclude the infinity tangent in odd degree

The trace vector cannot satisfy all rotated first-moment relations.
This concerns the trace of (1+w)/(1−w). The axis in a general residue
extension carries an additional nonconstant factor.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOddInfinity
open Finset VariableOrbitRayOrbitSum
open VariableOrbitRayFourier (oddPart residue)
open VariableOrbitRayObstruction (Relations centered)
open VariableOrbitRayWildAxis (ray)
noncomputable section
set_option maxHeartbeats 1000000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q

theorem center (lt : p<q) {v : ZMod p → ZMod q} (h : Relations v) (d : ℕ)
    (b : P) (nb : b≠0) : ∑ i : P, orbit q d i*v (b*i)=0 := by
  simp only [orbit,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have n := pow_ne_zero j (away lt)
  rw [← Equiv.sum_comp (Equiv.mulRight₀ ((q:P)^j) n)]
  refine Eq.trans ?_ (centered h _ (mul_ne_zero nb n))
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.mulRight₀_apply,mul_div_cancel_right₀ _ n]
  rw [mul_comm i,mul_assoc]

variable {K : Type*} [Field K] [Finite K] [Algebra (ZMod q) K] {w : K}
local notation "d" => Module.finrank (ZMod q) K
local notation "ι" => algebraMap (ZMod q) K

theorem obstruction (hw : IsPrimitiveRoot w p) (large : 2<p) (lt : p<q)
    (odd : Odd d) (short : d<q) :
    ¬Relations (fun i : P => traced q w i) := by
  intro rel
  apply VariableOrbitRayOddTrace.coefficient large lt odd short (VariableOrbitRayOddTrace.fixed hw)
  apply VariableOrbitRayOddConvolution.vanishing hw lt
  intro b
  simp_rw [trace_row hw lt]
  by_cases nb : b=0
  · simp [nb,traced,ray,phase]
  have e := congrArg (algebraMap Q K) (center lt rel d b nb)
  simp only [map_sum,map_mul,map_zero] at e
  simp_rw [mul_left_comm _ (-(p:K)),←mul_sum,e,mul_zero]

theorem nonzero (hw : IsPrimitiveRoot w p) (large : 2<p) (lt : p<q)
    (odd : Odd d) (short : d<q) : ∃ i : P, i≠0 ∧ traced q w i≠0 := by
  by_contra! h
  apply obstruction hw large lt odd short
  intro b nb
  refine sum_eq_zero fun i _ => ?_
  by_cases ni : i=0
  · simp [ni,residue]
  simp only [h _ (mul_ne_zero nb ni),mul_zero]

theorem excludes (hw : IsPrimitiveRoot w p) (large : 2<p) (lt : p<q)
    (odd : Odd d) (short : d<q)
    (v : P → Q) (rel : Relations v) {a : ZMod q} (nz : a≠0)
    (eq : ∀ i : P, i≠0 → v i=a*traced q w i) : False := by
  apply obstruction hw large lt odd short
  intro b nb
  apply mul_left_cancel₀ nz
  rw [mul_zero,←rel b nb,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases ni : i=0
  · simp [ni,residue]
  rw [eq _ (mul_ne_zero nb ni),mul_left_comm]

#print axioms obstruction
#print axioms nonzero
#print axioms excludes
end
end Proofs.Beal.VariableOrbitRayOddInfinity
