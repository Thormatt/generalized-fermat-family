module

public import Proofs.Beal.VariableOrbitMassIntegral
import Mathlib.Tactic

/-! # The same integral lift recovers every larger prime reduction -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassReduction
noncomputable section
set_option maxHeartbeats 1200000

open Polynomial
open VariableOrbitMassIntegral (F rational)
open VariableOrbitBridgeHeight (scale)
open VariableOrbitBernoulliRows (form_red)
open VariableOrbitBernoulliIntegral (Red)
open VariableOrbitBernoulliPolynomial (RedPoly)
open VariableOrbitBernoulliParity (col)

variable {p q n : ℕ} [Fact p.Prime] [hq : Fact q.Prime]

theorem nonzero (pq : p<q) (hn : 0<n) (lt : n<q) : (scale p n : ZMod q) ≠ 0 := by
  have fac : (n.factorial:ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial hq.out]
    exact not_le.mpr lt
  have nz (a : ℕ) (pos : 0<a) (small : a<q) : (a:ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt pos small
  rw [scale,Nat.cast_mul,Nat.cast_mul]
  exact mul_ne_zero (mul_ne_zero fac (nz n hn lt)) (nz p (NeZero.pos p) pq)

theorem reduced (g : (ZMod p)ˣ) (pq : p<q) (hn : 0<n) (lt : n<q) :
    (F g n).map (Int.castRingHom (ZMod q)) = C (scale p n : ZMod q) * col q g n := by
  have h : RedPoly q ((F g n).map (Int.castRingHom ℚ))
      (C (scale p n : ZMod q) * col q g n) := by
    rw [rational g hn]
    exact (RedPoly.C (Red.natCast _)).mul (form_red pq.ne hn lt)
  ext i
  have e := h i
  simp only [coeff_map,Int.coe_castRingHom] at e ⊢
  exact (Red.intCast _).unique e

#print axioms nonzero
#print axioms reduced

end
end Proofs.Beal.VariableOrbitMassReduction
