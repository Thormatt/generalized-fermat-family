module

public import Proofs.Beal.VariableOrbitProjectSystem
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Tactic

/-! # The two coefficient polynomials of the interpolating section

The interpolation quotient need not be reduced. We check invertibility of
the denominator by evaluation at the two (possibly coincident) roots.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectSection
open Finset Polynomial VariableOrbitProjectSystem
noncomputable section

variable {g : ℕ} {R : Type*} [CommRing R]

def linear (π r : R) (G : R[X]) (B : Fin (g+1) → R[X]) : R[X] :=
  C r * ∑ l : Fin (g+1), C π^(g+1-l.val) * G^l.val * B l

def base (π r : R) (G : R[X]) (A : Fin (g+1) → R[X]) : R[X] :=
  G^(g+1) + linear π r G A

theorem evaluate (π r : R) (G : R[X]) (A B : Fin (g+1) → R[X]) (Z : R[X]) :
    (base π r G A).comp Z + X * (linear π r G B).comp Z =
    value (C π) (C r) X (G.comp Z) (fun l => (A l).comp Z) (fun l => (B l).comp Z) := by
  simp only [base,linear,value,add_comp,mul_comp,Polynomial.sum_comp,C_comp,pow_comp]
  rw [add_assoc,← mul_assoc X,mul_comm X (C r),mul_assoc (C r),←mul_add]
  congr 2
  rw [mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun l _ => by ring

theorem vanish (π r : R) (G H : R[X]) (A B : Fin (g+1) → R[X]) (Z M L : R[X])
    (curve : L ∣ (G*H).comp Z - C π*X^2)
    (second : L ∣ row X (H.comp Z) (fun l => (A l).comp Z) (fun l => (B l).comp Z) - M)
    (modulus : L = X^(2*g+2) + C r*M) (unit : IsCoprime L (H.comp Z)) :
    L ∣ (base π r G A).comp Z + X * (linear π r G B).comp Z := by
  rw [evaluate]
  rw [mul_comp] at curve
  exact divides curve second modulus unit

theorem at_root {P : R[X]} {a : R} (h : IsUnit (P.eval a)) :
    IsCoprime (X - C a) P := by
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨b,hb⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := a)
  refine ⟨-C w * b,C w,?_⟩
  have hu : C (P.eval a)*C w = 1 := by rw [←map_mul,hw,map_one]
  rw [sub_eq_iff_eq_add.mp hb]
  linear_combination hu

theorem coprime {q : ℕ} {u w : R} {P : R[X]}
    (hu : IsUnit (P.eval u)) (hw : IsUnit (P.eval (-w))) :
    IsCoprime ((X - C u)^q*(X+C w)) P := by
  have last := at_root hw
  rw [map_neg,sub_neg_eq_add] at last
  exact (IsCoprime.pow_left (at_root hu)).mul_left last

variable {k : Type*} [Field k] {π : R} [IsAdicComplete (Ideal.span {π}) R]
    {red : R →+* k} (surj : Function.Surjective red)
    (ker : ∀ x, red x = 0 ↔ π ∣ x)

include surj ker in
theorem denominator {Z H : R[X]} {α : k} {q : ℕ} {u w : R}
    (hz : Z.map red = C α) (nz : (H.map red).eval α ≠ 0) :
    IsCoprime ((X - C u)^q*(X+C w)) (H.comp Z) := by
  have unit (v : R) : IsUnit ((H.comp Z).eval v) := by
    let b := (H.comp Z).eval v
    have live : red b ≠ 0 := by
      change red ((H.comp Z).eval v) ≠ 0
      rw [← eval₂_at_apply,← eval_map,map_comp,hz,eval_comp,eval_C]
      exact nz
    obtain ⟨c,hc⟩ := surj (red b)⁻¹
    have d : π ∣ b*c-1 := (ker _).mp (by rw [map_sub,map_mul,hc,mul_inv_cancel₀ live,map_one,sub_self])
    exact isUnit_of_mul_isUnit_left (y:=c) (Ideal.isUnit_of_sub_one_mem_jacobson _
      (IsAdicComplete.le_jacobson (Ideal.span {π}) (Ideal.mem_span_singleton.mpr d)))
  exact coprime (unit _) (unit _)

#print axioms evaluate
#print axioms vanish
#print axioms at_root
#print axioms coprime
#print axioms denominator
end
end Proofs.Beal.VariableOrbitProjectSection
