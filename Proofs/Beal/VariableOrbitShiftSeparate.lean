module

public import Proofs.Beal.VariableOrbitProjectAxisNormalize
import Mathlib.Tactic

/-! # Separation of the two shifted products -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftSeparate
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectAxisNormalize (t phase_neg)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {B : Type*} [Field B] [CharZero B] {v : B} {a b : ℤ}

omit hp hq in
private theorem denominator {u : B} (hu : u^p=1) (odd : Odd p) (ha : ¬ (q:ℤ) ∣ a)
    (hb : (q:ℤ) ∣ b) : (a:B)+b*u≠0 := by
  intro bad
  have e := congrArg (fun x : B => x^p) (eq_neg_of_add_eq_zero_left bad)
  rw [odd.neg_pow,mul_pow,hu,mul_one] at e
  have e' : a^p = -(b^p) := by exact_mod_cast e
  apply ha
  have neg : a= -b := odd.pow_injective (by change a^p=(-b)^p; rw [odd.neg_pow,e'])
  rw [neg]
  exact dvd_neg.mpr hb

omit [CharZero B] in
private theorem difference {A B' x y : B} (nx : A+B'*x≠0)
    (ny : A+B'*y≠0) :
    let r := fun z : B => B'*z/(A+B'*z)
    (r x * (1-r x) - r y * (1-r y)) * ((A+B'*x)^2*(A+B'*y)^2) =
      A*B'*(x-y)*(A^2-B'^2*(x*y)) := by
  dsimp only
  field_simp
  ring

theorem separate (hv : IsPrimitiveRoot v p) (op : 2<p)
    (cop : IsCoprime a b) (depth : (q:ℤ)^2 ∣ b) (nz : b≠0)
    (h : ZMod p) (h0 : h≠0) :
    t a b v h*(1-t a b v h) ≠ t a b v (-h)*(1-t a b v (-h)) := by
  have prime := Nat.prime_iff_prime_int.mp hq.out
  have hb : (q:ℤ) ∣ b := (dvd_pow_self _ (by decide : 2≠0)).trans depth
  have ha : ¬ (q:ℤ) ∣ a := fun d => prime.not_isUnit (cop.isUnit_of_dvd' d hb)
  have az : (a:B)≠0 := Int.cast_ne_zero.mpr (fun e => ha (e.symm ▸ dvd_zero _))
  have bz : (b:B)≠0 := Int.cast_ne_zero.mpr nz
  have nSq : (a:B)^2-(b:B)^2≠0 := by
    intro e
    have e' : a^2=b^2 := by exact_mod_cast sub_eq_zero.mp e
    have dl : (q:ℤ) ∣ a^2 := by rw [e']; exact dvd_pow hb (by decide)
    exact ha (prime.dvd_of_dvd_pow dl)
  have prim := hv.pow_of_coprime _ (ZMod.val_coe_unit_coprime (Units.mk0 h h0))
  change IsPrimitiveRoot (v^h.val) p at prim
  have xz := prim.ne_zero hp.out.ne_zero
  have ne : v^h.val - (v^h.val)⁻¹ ≠ 0 := by
    intro e
    have eq : (v^h.val)^2=1 := by
      rw [sq,show (v^h.val)*(v^h.val)=1 from
        (congrArg ((v^h.val)*·) (sub_eq_zero.mp e)).trans (mul_inv_cancel₀ xz)]
    exact Nat.not_dvd_of_pos_of_lt (by decide) op ((prim.pow_eq_one_iff_dvd 2).mp eq)
  have odd := hp.out.odd_of_ne_two op.ne'
  have nx := denominator prim.pow_eq_one odd ha hb
  have ny := denominator (show ((v^h.val)⁻¹)^p=1 by rw [inv_pow,prim.pow_eq_one,inv_one]) odd ha hb
  have strong := difference nx ny
  intro e
  simp only [t,phase_neg hv] at e
  dsimp only at strong
  rw [e,sub_self,zero_mul,mul_inv_cancel₀ xz,mul_one] at strong
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero az bz) ne) nSq strong.symm

#print axioms separate

end
end Proofs.Beal.VariableOrbitShiftSeparate
