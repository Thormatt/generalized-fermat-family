module

public import Proofs.Beal.VariableOrbitRankAxis
import Mathlib.Tactic

/-! # Four rational diagonal inputs before the Frobenius difference

The labels 1,3,5,7 and their doubles occupy eight different sign pairs.
This avoids a separate estimate for cycles of the doubling permutation.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRational
noncomputable section

open Finset VariableOrbitRayOrbitSum
open VariableOrbitRankOrbit (tangent)
open VariableOrbitRayWildAxis (ray)
open VariableOrbitJacobiLinear (Certificate)
set_option maxHeartbeats 1100000

variable {p q : ℕ} {K I : Type*} [Field K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q

def indices : Fin 4 → ℕ := ![1,3,5,7]
def labels (p : ℕ) (i : Fin 4) : ZMod p := indices i
def both (i : Bool × Fin 4) : ℕ :=
  if i.1 then 2 * indices i.2 else indices i.2

def value (w : K) (x : P) : K := (1-phase w x)/(1+phase w x)

theorem identity (z : K) (sq : z^2 ≠ 1) :
    (1-z)/(1+z) = 2 * ray (z^2) - ray z := by
  have h := sub_ne_zero.mpr (Ne.symm sq)
  have prod : (1-z)*(1+z) ≠ 0 := by rwa [show (1-z)*(1+z)=1-z^2 by ring]
  obtain ⟨m,n⟩ := mul_ne_zero_iff.mp prod
  unfold ray
  field_simp
  ring

variable [hp : Fact p.Prime]

theorem doubled (hw : IsPrimitiveRoot w p) {x : P} (nz : 2*x ≠ 0) :
    value w x = 2*tangent w (2*x) - tangent w x := by
  have e : phase w (2*x) = phase w x ^ 2 := by rw [two_mul, add hw.pow_eq_one, sq]
  have h := (primitive hw nz).ne_one hp.out.one_lt
  rw [e] at h
  unfold value tangent
  rw [e, identity _ h]

variable [Fact q.Prime] [Algebra (ZMod q) K]

theorem combine [Fintype I] (f : Bool × I → K) (ind : LinearIndependent Q f) :
    LinearIndependent Q (fun i => 2*f (true,i)-f (false,i)) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c h i
  let d (x : Bool × I) : Q := if x.1 then c x.2 * 2 else -c x.2
  have all : ∑ x, d x • f x = 0 := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool,←sum_add_distrib]
    simp only [d,ite_true,Bool.false_eq_true,ite_false,Algebra.smul_def,
      map_mul,map_ofNat,map_neg,neg_mul,mul_assoc,←sub_eq_add_neg,←mul_sub]
    simpa only [Algebra.smul_def] using h
  have e := Fintype.linearIndependent_iff.mp ind d all (false,i)
  simpa [d] using e

theorem independent (hw : IsPrimitiveRoot w p) (big : 32 < p) (ne : p ≠ q)
    (large : 2 < q) {L : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) L)
    (size : 2*orderOf ((q:P)^2) = p-1) :
    LinearIndependent Q (fun i => value w (labels p i)) := by
  obtain ⟨inj,op⟩ := VariableOrbitRankAxis.separated big both (by decide) (by decide)
  have li := VariableOrbitRankBase.independent hw ne large size base
    (fun i => (both i:P)) inj op
  have eq (i : Fin 4) : (both (true,i):P) = 2*labels p i := by
    simp [both,labels]
  have nz (i : Fin 4) : 2*labels p i ≠ 0 := by
    intro e
    exact op (true,i) (true,i) (by rw [eq,e,neg_zero])
  simp_rw [doubled hw (nz _)]
  simpa only [eq,show ∀ i, (both (false,i):P) = labels p i from fun _ => rfl] using
    combine _ li

theorem half (hw : IsPrimitiveRoot w p) (big : 32 < p) (ne : p ≠ q)
    (large : 2 < q) {L : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) L)
    (degree : Odd (orderOf (q:P))) (size : 2*orderOf (q:P) = p-1) :
    LinearIndependent Q (fun i => value w (labels p i)) :=
  independent hw big ne large base (by rw [Nat.Coprime.orderOf_pow
    (Nat.coprime_two_right.mpr degree),size])

#print axioms identity
#print axioms doubled
#print axioms combine
#print axioms independent
#print axioms half

end
end Proofs.Beal.VariableOrbitRankRational
