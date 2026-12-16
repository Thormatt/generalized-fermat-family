module

public import Proofs.Beal.VariableOrbitSumAffine
import Mathlib.Tactic

/-! # Two lifts of the same place remove the unknown branch exponent -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSumPaired
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization VariableOrbitLastPreimage
open VariableOrbitSymbolAction (act)
open VariableOrbitInflation (onto)

variable {q : ℕ} {L K : Type*} [Field L] [Field K] [CharZero K]
  (f : L →+* K) (J : L ≃+* L) {c : L} {b : K}

theorem opposite (nb : b ≠ 0) : b ≠ -b := by
  intro eq
  have h : 2*b=0 := by rw [two_mul];exact eq_neg_iff_add_eq_zero.mp eq
  exact mul_ne_zero two_ne_zero nb h

omit [CharZero K] in
theorem image (x : PowerClasses q L) :
    powerMap q f (act q J x) = powerMap q (f.comp J.toRingHom) x := by
  obtain ⟨v,rfl⟩ := onto x
  rfl

open scoped Classical in
def offset (q : ℕ) (b : K) (c : L) (a : PowerClasses q K) (f : L →+* K) :=
  if f c=b then a^2 else (a⁻¹)^2

theorem ratio {G : Type*} [CommGroup G] (a t : G) (i j : ℤ) :
    a*t^i / (a⁻¹*t^j) = a^2 * t^(i-j) := by
  rw [mul_div_mul_comm,div_inv_eq_mul,zpow_sub,sq,div_eq_mul_inv]

theorem ratio' {G : Type*} [CommGroup G] (a t : G) (i j : ℤ) :
    a⁻¹*t^i / (a*t^j) = (a⁻¹)^2 * t^(i-j) := by
  simpa only [inv_inv] using ratio a⁻¹ t i j

theorem paired (nb : b ≠ 0) (neg : J c= -c)
    {t a : PowerClasses q K} {x : PowerClasses q L}
    (pos : Restrict q b c t a f x) (opp : Restrict q b c t a (f.comp J.toRingHom) x) :
    ∃ m : ℤ, powerMap q f (x/act q J x) = offset q b c a f * t^m := by
  classical
  have fc : (f.comp J.toRingHom) c= -f c := by
    change f (J c)=_
    rw [neg,map_neg]
  rw [map_div,image]
  rcases pos with ⟨h,i,hi⟩|⟨h,i,hi⟩ <;> rcases opp with ⟨k,j,hj⟩|⟨k,j,hj⟩
  · rw [fc,h] at k
    exact (opposite nb k.symm).elim
  · refine ⟨i-j,?_⟩
    rw [hi,hj,offset,ite_eq_left h]
    exact ratio (G:=PowerClasses q K) _ _ _ _
  · refine ⟨i-j,?_⟩
    rw [hi,hj,offset,ite_eq_right (by rw [h];exact (opposite nb).symm)]
    exact ratio' (G:=PowerClasses q K) a t i j
  · rw [fc,h,neg_neg] at k
    exact (opposite nb k).elim

#print axioms paired

end
end Proofs.Beal.VariableOrbitSumPaired
