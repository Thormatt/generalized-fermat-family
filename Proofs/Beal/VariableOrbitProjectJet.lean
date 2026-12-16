module

public import Proofs.Beal.VariableOrbitProjectPair
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! # Converting a polynomial jet to divisibility by a point ideal power -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectJet
open Polynomial VariableOrbitProjectPoint VariableOrbitProjectPair
noncomputable section
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] {R : Type*} [CommRing R]

/-- A factor congruent to a unit modulo I cancels modulo every power of I. -/
private theorem cancel {I : Ideal R} {m : ℕ} {a b c : R} (unit : IsUnit c)
    (small : b-c ∈ I) (h : a*b ∈ I^m) : a ∈ I^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prev := ih (Ideal.pow_le_pow_right (Nat.le_succ _) h)
    have err := Ideal.mul_mem_mul prev small
    rw [← pow_succ,mul_sub] at err
    have main := (I^(m+1)).sub_mem h err
    rw [sub_sub_cancel] at main
    have dvd : c ∣ 1 := unit.dvd
    exact (I^(m+1)).mem_of_dvd (by simpa only [mul_one] using mul_dvd_mul_left a dvd) main

private theorem difference (φ ψ : k[X] →+* R) (agree : ∀ a, ψ (C a) = φ (C a))
    (P : k[X]) : φ X - ψ X ∣ φ P - ψ P := by
  induction P using Polynomial.induction_on' with
  | add P Q h k =>
    rw [map_add, map_add,add_sub_add_comm]
    exact dvd_add h k
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, agree, map_pow, map_pow, ← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _

/-- Two abscissae reducing to the same simple point coincide to the
order to which the curve equations agree. -/
theorem simple {φ ψ : k[X] →+* R} (agree : ∀ a, ψ (C a) = φ (C a))
    {I : Ideal R} {m : ℕ} {x : k} {f : k[X]}
    (near : φ (X-C x) ∈ I) (near' : ψ (X-C x) ∈ I)
    (nd : f.derivative.eval x ≠ 0) (eq : φ f - ψ f ∈ I^m) :
    ∀ P : k[X], φ P - ψ P ∈ I^m := by
  obtain ⟨G,hG,dG⟩ := factor f x
  obtain ⟨W,hW⟩ := difference φ ψ agree G
  let D := φ G + ψ (X-C x)*W
  have tail : φ G - φ (C (G.eval x)) ∈ I := by
    rw [← map_sub]
    exact I.mem_of_dvd (map_dvd φ (dvd_iff_isRoot.mpr (by simp [IsRoot]))) near
  have small : D - φ (C (G.eval x)) ∈ I := by
    rw [show D - φ (C (G.eval x)) = φ G - φ (C (G.eval x)) + ψ (X-C x)*W by unfold D; ring]
    exact I.add_mem tail (I.mul_mem_right _ near')
  have unit : IsUnit (φ (C (G.eval x))) := by
    rw [dG]
    exact ((isUnit_iff_ne_zero.mpr nd).map C).map φ
  have row : (φ X - ψ X)*D = φ f - ψ f := by
    calc
      _ = φ ((X-C x)*G) - ψ ((X-C x)*G) := by
        rw [map_mul, map_mul]
        unfold D
        rw [mul_add, mul_left_comm (φ X - ψ X) (ψ _), ←hW, map_sub, map_sub, agree]
        ring
      _ = _ := by rw [←hG,map_sub,map_sub,agree,sub_sub_sub_cancel_right]
  have dx : φ X - ψ X ∈ I^m := cancel unit small (row.symm ▸ eq)
  exact fun P => (I^m).mem_of_dvd (difference φ ψ agree P) dx

variable {f Z : k[X]} {u : k} {z : Coordinates f} {n : ℕ}

/-- In the graph parameter V, both divisibilities are ordinary
univariate polynomial divisibilities over the field. -/
theorem jet (nd : f.derivative.eval (Z.eval u) ≠ 0)
    (curve : (X-C u)^n ∣ f.comp Z - X^2)
    (vanish : (X-C u)^n ∣ z.re.comp Z + X*z.im.comp Z) :
    z ∈ point f (Z.eval u) u ^ n := by
  let I := point f (Z.eval u) u
  let ψ := (atV f).comp (compRingHom Z)
  have agree (a : k) : ψ (C a) = atX f (C a) := by simp [ψ]
  have near : ψ (X-C (Z.eval u)) ∈ I := by
    change atV f ((X-C (Z.eval u)).comp Z) ∈ I
    rw [sub_comp,X_comp,C_comp]
    exact I.mem_of_dvd (map_dvd (atV f) (dvd_iff_isRoot.mpr (by simp [IsRoot])))
      (vertical _ _ _)
  have mem {P : k[X]} (dv : (X-C u)^n ∣ P) : atV f P ∈ I^n := by
    apply (I^n).mem_of_dvd (map_dvd _ dv)
    rw [map_pow]
    exact Ideal.pow_mem_pow (vertical _ _ _) _
  have he : atX f f - ψ f ∈ I^n := by
    have h := (I^n).neg_mem (mem curve)
    rw [map_sub,map_pow,atV_X,equation,neg_sub] at h
    exact h
  have step := simple agree (horizontal f _ _) near nd he
  have h := mem vanish
  rw [map_add,map_mul,atV_X] at h
  have main := (I^n).add_mem h ((I^n).add_mem (step z.re)
    ((I^n).mul_mem_left (ordinate f) (step z.im)))
  change ψ z.re + ordinate f * ψ z.im +
    ((atX f z.re - ψ z.re) + ordinate f * (atX f z.im - ψ z.im)) ∈ I^n at main
  rw [mul_sub, ← add_sub_add_comm, add_sub_cancel] at main
  exact (expansion f z).symm ▸ main

#print axioms simple
#print axioms jet
end
end Proofs.Beal.VariableOrbitProjectJet
