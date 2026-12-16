module

public import Proofs.Beal.VariableOrbitRayOddGeneral
import Mathlib.Tactic

/-! # The exact trace obstruction when q is coprime to p−1

Both prime orderings are allowed. The equivalence uses no parity
or upper bound on the residue degree.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOddBoth
open Finset VariableOrbitRayOrbitSum
open VariableOrbitRayFourier (oddPart residue)
open VariableOrbitRayObstruction (Relations)
open VariableOrbitRayWildAxis (ray)
open VariableOrbitRayOddGeneral (center coefficient)
noncomputable section
set_option maxHeartbeats 1300000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
variable {K : Type*} [Field K] [Finite K] [Algebra (ZMod q) K] {w : K}
local notation "d" => Module.finrank (ZMod q) K
local notation "ι" => algebraMap (ZMod q) K

theorem vanish (hw : IsPrimitiveRoot w p) (ne : p≠q) (cop : q.Coprime (p-1))
    (rel : Relations (fun i : P => traced q w i)) :
    ∀ i : P, orbit q d i=0 := by
  apply VariableOrbitRayOddReduced.vanishing hw ne
    cop (orbit q d : P → Q)
  intro b
  simp_rw [VariableOrbitRayOddGeneral.trace_row hw ne]
  by_cases nb : b=0
  · simp [nb,traced,ray,phase]
  have e := congrArg (algebraMap Q K) (center ne rel d b nb)
  simp only [map_sum,map_mul,map_zero] at e
  simp_rw [mul_left_comm _ (-(p:K)),←mul_sum,e,mul_zero]

theorem traced_zero (hw : IsPrimitiveRoot w p) (ne : p≠q)
    (zero : ∀ i : P, orbit q d i=0) (u : P) : traced q w u=0 := by
  have np : (p:Q)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (hq.out.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq.out hp.out).mpr ne.symm))
  have n : (p:K) ≠ 0 := by
    rw [←map_natCast ι]
    exact (map_ne_zero_iff _ (algebraMap Q K).injective).mpr np
  have e := VariableOrbitRayOddGeneral.trace_row (q:=q) hw ne u
  simp only [zero,map_zero,zero_mul,sum_const_zero] at e
  exact (map_eq_zero_iff _ (algebraMap Q K).injective).mp
    ((mul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr n))

theorem iff_zero (hw : IsPrimitiveRoot w p) (ne : p≠q) (cop : q.Coprime (p-1)) :
    Relations (fun i : P => traced q w i) ↔ ∀ i : P, orbit q d i=0 := by
  refine ⟨vanish hw ne cop,?_⟩
  intro zero b _
  simp only [traced_zero hw ne zero,mul_zero,sum_const_zero]

theorem iff_nonzero (hw : IsPrimitiveRoot w p) (ne : p≠q) (cop : q.Coprime (p-1)) :
    ¬Relations (fun i : P => traced q w i) ↔ ∃ i : P, orbit q d i≠0 := by
  rw [iff_zero hw ne cop,not_forall]

theorem obstruction (hw : IsPrimitiveRoot w p) (large : 2<p) (ne : p≠q)
    (cop : q.Coprime (p-1)) (odd : Odd d) (short : d<q) :
    ¬Relations (fun i : P => traced q w i) := by
  exact (iff_nonzero hw ne cop).mpr
    ⟨1,coefficient large ne odd short (VariableOrbitRayOddTrace.fixed hw)⟩

theorem nonzero (hw : IsPrimitiveRoot w p) (ne : p≠q) (cop : q.Coprime (p-1))
    (live : ∃ i : P, orbit q d i≠0) : ∃ i : P, i≠0 ∧ traced q w i≠0 := by
  by_contra! h
  apply (iff_nonzero hw ne cop).mpr live
  intro b nb
  refine sum_eq_zero fun i _ => ?_
  by_cases ni : i=0
  · simp [ni,residue]
  simp only [h _ (mul_ne_zero nb ni),mul_zero]

theorem excludes (hw : IsPrimitiveRoot w p) (ne : p≠q) (cop : q.Coprime (p-1))
    (live : ∃ i : P, orbit q d i≠0)
    (v : P → Q) (rel : Relations v) {a : ZMod q} (nz : a≠0)
    (eq : ∀ i : P, i≠0 → v i=a*traced q w i) : False := by
  apply (iff_nonzero hw ne cop).mpr live
  intro b nb
  apply mul_left_cancel₀ nz
  rw [mul_zero,←rel b nb,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases ni : i=0
  · simp [ni,residue]
  rw [eq _ (mul_ne_zero nb ni),mul_left_comm]

#print axioms iff_zero
#print axioms iff_nonzero
#print axioms obstruction
#print axioms nonzero
#print axioms excludes
end
end Proofs.Beal.VariableOrbitRayOddBoth
