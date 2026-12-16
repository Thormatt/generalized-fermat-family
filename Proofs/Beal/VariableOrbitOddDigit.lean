module

public import Proofs.Beal.VariableOrbitOddLift
public import Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # An integral representative of the rational digit with controlled degree -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDigit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitOddSlopeDegree (part)
open VariableOrbitOddLift (π)
variable {q : ℕ} [hq : Fact q.Prime]
local notation "S" => ZMod (q^2)
local notation "F" => ZMod q
local notation "red" => Int.castRingHom (ZMod q)
local notation "red₂" => Int.castRingHom (ZMod (q^2))

theorem mod_q (a b : ℤ) :
    (part q a b).map red = (part q b a).map red := by
  simp only [part,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,map_C,map_X,
    add_pow_char,mul_pow,← C_pow,ZMod.pow_card]
  exact mul_comm _ _

theorem exists_digit (a b : ℤ) :
    ∃ D : ℤ[X], part q a b - part q b a = C (q:ℤ)*D := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  have eq : (part q a b - part q b a).map red = 0 := by
    rw [Polynomial.map_sub,mod_q,sub_self]
  intro i
  have h := congrArg (fun f => AddMonoidAlgebra.coeff f i) eq
  simp only [coeff_map,coeff_zero,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact h

variable {a b : ℤ} {D : ℤ[X]} (eq : part q a b - part q b a = C (q:ℤ)*D)
include eq

theorem bounds :
    ((part q b a).map red).natDegree ≤ 2*q ∧ (D.map red).natDegree ≤ 2*q := by
  refine ⟨natDegree_map_le.trans (VariableOrbitOddSlopeDegree.degree _ _ _),natDegree_map_le.trans ?_⟩
  rw [←natDegree_C_mul (show (q:ℤ) ≠ 0 by exact_mod_cast hq.out.ne_zero) (p:=D),←eq]
  exact (natDegree_sub_le _ _).trans <| max_le (VariableOrbitOddSlopeDegree.degree _ _ _)
    (VariableOrbitOddSlopeDegree.degree _ _ _)

omit hq in
theorem shifted :
    part q (a:S) b - part q (b:S) a = C (q:S)*(D.map red₂) := by
  have r := congrArg (Polynomial.map red₂) eq
  simpa only [part,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    map_C,map_X,Int.coe_castRingHom,Int.cast_natCast] using r

theorem point (hab : IsCoprime a b) (odd : Odd q) :
    ∃ t : F, (D.map red).eval t = 0 ∧ ((part q b a).map red).eval t ≠ 0 := by
  obtain ⟨t,hz,hu⟩ := VariableOrbitOddLift.witness hab odd (shifted eq)
  have comp : (π q).comp red₂ = red := by ext; simp
  rw [Polynomial.map_map,comp] at hz
  exact ⟨t,hz,by simpa only [part,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,
    map_X,map_C,Polynomial.map_intCast,map_intCast,Int.coe_castRingHom] using hu⟩

theorem vanish (h : D.map red = 0) : VariableSlope.crossDifference q a b = 0 := by
  refine (shifted eq).trans ((VariableOrbitOddLift.cancel _).mpr ?_)
  have comp : (π q).comp red₂ = red := by ext; simp
  rwa [Polynomial.map_map,comp]

#print axioms exists_digit
#print axioms bounds
#print axioms point
#print axioms vanish

end
end Proofs.Beal.VariableOrbitOddDigit
