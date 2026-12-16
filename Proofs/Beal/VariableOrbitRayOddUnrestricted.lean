module

public import Proofs.Beal.VariableOrbitRayOddCorrelation
import Mathlib.Tactic

/-! # Characterization of the weighted trace identities for any two distinct primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOddUnrestricted
open Finset MonoidAlgebra
open VariableOrbitRayReduced (table)
open VariableOrbitRayOrbitSum (orbit phase traced)
open VariableOrbitRayOddCorrelation (corr)
open VariableOrbitRayFourier (residue)
open VariableOrbitRayObstruction (Relations)
open VariableOrbitRayOddConvolution (fourier at_single)
open VariableOrbitRayWildAxis (ray)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod q) K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "D" => Module.finrank (ZMod q) K
local notation "ι" => algebraMap (ZMod q) K

theorem iff_zero (hw : IsPrimitiveRoot w p) (ne : p≠q) :
    Relations (fun i : P => traced q w i) ↔ ∀ y : P, corr q D y=0 := by
  rw [←VariableOrbitRayOddCorrelation.zero]
  constructor
  · intro rel
    apply VariableOrbitRayOddReduced.injective hw ne
    intro b
    rw [VariableOrbitRayOddSaturation.row hw ne]
    by_cases nb : b=0
    · simp [nb,traced,phase,ray]
    rw [rel b nb,map_zero,mul_zero]
  · intro zero b _
    have e := VariableOrbitRayOddSaturation.row hw ne (residue q) b
    rw [zero,map_zero] at e
    have np : (p:Q)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
      (hq.out.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq.out hp.out).mpr ne.symm))
    have n : (p:K) ≠ 0 := by
      rw [←map_natCast ι]
      exact (map_ne_zero_iff _ (algebraMap Q K).injective).mpr np
    exact (map_eq_zero_iff _ (algebraMap Q K).injective).mp
      ((mul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr n))

theorem iff_nonzero (hw : IsPrimitiveRoot w p) (ne : p≠q) :
    ¬Relations (fun i : P => traced q w i) ↔ ∃ y : P, corr q D y≠0 := by
  rw [iff_zero hw ne,not_forall]

theorem trace_iff (hw : IsPrimitiveRoot w p) (ne : p≠q) :
    (∀ i : P, traced q w i=0) ↔ ∀ i : P, orbit q D i=0 := by
  refine ⟨?_,VariableOrbitRayOddBoth.traced_zero hw ne⟩
  intro empty
  have e : table (orbit q D : P → Q)=0 := by
    apply VariableOrbitRayOddReduced.injective hw ne
    intro b
    simp only [table,map_sum,at_single,VariableOrbitRayOddGeneral.trace_row hw ne b,
      empty,map_zero,mul_zero]
  intro i
  have h := congrArg (fun z : MonoidAlgebra Q P => z.coeff i) e
  simpa [table,coeff_single,Finsupp.single_apply] using h

theorem distinction (hw : IsPrimitiveRoot w p) (ne : p≠q)
    (live : ∃ y : P, orbit q D y≠0)
    (empty : ∀ y : P, corr q D y=0) :
    (∃ i : P, i≠0 ∧ traced q w i≠0) ∧ Relations (fun i : P => traced q w i) := by
  refine ⟨?_,(iff_zero hw ne).mpr empty⟩
  by_contra! h
  obtain ⟨y,hy⟩ := live
  apply hy
  apply (trace_iff hw ne).mp _ y
  intro i
  by_cases ni : i=0
  · simp [ni,traced,phase,ray]
  exact h i ni

theorem excludes (hw : IsPrimitiveRoot w p) (ne : p≠q) (live : ∃ i : P, corr q D i≠0)
    (v : P → Q) (rel : Relations v) {a : ZMod q} (nz : a≠0)
    (eq : ∀ i : P, i≠0 → v i=a*traced q w i) : False := by
  apply (iff_nonzero hw ne).mpr live
  intro b nb
  apply mul_left_cancel₀ nz
  rw [mul_zero,←rel b nb,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases ni : i=0
  · simp [ni,residue]
  rw [eq _ (mul_ne_zero nb ni),mul_left_comm]

#print axioms iff_zero
#print axioms iff_nonzero
#print axioms trace_iff
#print axioms distinction
#print axioms excludes
end
end Proofs.Beal.VariableOrbitRayOddUnrestricted
