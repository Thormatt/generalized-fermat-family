module

public import Proofs.Beal.VariableOrbitRayShiftFoldDual
import Mathlib.Tactic

/-! # Propagation of a zero digit to all nonconstant folded coefficients -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftOrbitDual
open scoped Fin.CommRing
open Finset VariableWitt VariableCusp VariableSplitWitt VariableFoldedMatrix
open VariableOrbitRayShiftDigit VariableOrbitRayShiftDouble
open VariableOrbitRayShiftFourier VariableOrbitRayUnitFold
open VariableOrbitRayShiftFoldDual VariableOrbitRayShiftOrbit
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharP K q] [Finite K] {w : K}
    (h : VariableAwayFields.Range p q) (br : Branch) (odd : Odd q)
    (hw : IsPrimitiveRoot w p) (c : DigitData p q)
local notation "u" => RingEquiv.symm (ZMod.finEquiv p)
local notation "ι" => ZMod.castHom (dvd_refl q) K

theorem at_roots (full : Full p q) (no : ¬Shift h br odd hw) :
    ∃ (r : ZMod q) (t : K), ∀ z : K, IsPrimitiveRoot z p →
      row c (z^2) - ι r * row c z - t = 0 := by
  have aux {z : K} (hz : IsPrimitiveRoot z p) := hz.pow_of_coprime 2
    ((Nat.coprime_primes Nat.prime_two hp.out).mpr h.odd.ne)
  by_cases e : br = .axis
  · subst br
    refine ⟨1,0,fun z hz => ?_⟩
    have a := invisible h odd hw .axis full no hz
    rw [axis,formula (aux hz) c,formula hz c] at a
    rw [map_one]
    linear_combination -a
  · refine ⟨2,(constant p q br:K)*D (p:W q K),fun z hz => ?_⟩
    have a := invisible h odd hw br full no hz
    rw [infinity h odd hz br e,formula (aux hz) c,formula hz c] at a
    rw [map_ofNat]
    linear_combination -a

omit [Finite K] in
include hw h in
theorem frequency (x : ZMod p) (nx : x ≠ 0) (r : ZMod q) (t : K) :
    project w p (u x⁻¹).val (fun z => row c (z^2) - ι r * row c z - t) =
    (p:K) * ι (vector c (2*x) - r * vector c x) := by
  have nz : 0 ≠ (u x⁻¹).val := by
    intro e
    apply inv_ne_zero nx
    apply (u).injective
    rw [map_zero]
    exact Fin.ext e.symm
  have one := projection hw c x (n:=1) (by simp)
  have two := projection hw c x (n:=2) (by
    rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) h.odd)
  have base := monomial hw hp.out.pos (u x⁻¹).isLt t 0
  simp only [pow_one,Nat.cast_one,one_mul] at one
  simp only [Nat.cast_ofNat] at two
  rw [Nat.zero_mod,ite_eq_right nz,mul_zero] at base
  simp only [pow_zero,mul_one] at base
  simp only [project,sub_div,mul_div_assoc,sum_sub_distrib,←mul_sum] at base one two ⊢
  rw [two,one,base,map_sub,map_mul]
  ring

theorem relation (full : Full p q) (no : ¬Shift h br odd hw) :
    ∃ r b : ZMod q, ∀ x : ZMod p, x ≠ 0 → vector c (2*x) - r*vector c x=b := by
  obtain ⟨r,t,z⟩ := at_roots h br odd hw c full no
  refine ⟨r,vector c (2*1) - r*vector c 1,fun x nx => ?_⟩
  have nz : (p:K)≠0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff K q,Nat.dvd_prime hp.out]
    exact not_or.mpr ⟨hq.out.ne_one,h.ne⟩
  apply (ι).injective
  apply mul_left_cancel₀ nz
  rw [←frequency h hw c x nx,←frequency h hw c 1 one_ne_zero,
    vanishing hw _ z,vanishing hw _ z]

#print axioms at_roots
#print axioms frequency
#print axioms relation

end
end Proofs.Beal.VariableOrbitRayShiftOrbitDual
