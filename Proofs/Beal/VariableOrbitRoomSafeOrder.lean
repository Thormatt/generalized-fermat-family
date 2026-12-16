module

public import Proofs.Beal.VariableOrbitRoomSafeRatio
import Mathlib.Tactic

/-! # The equal-sign samples force an even image order at most four -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeOrder
open Finset VariableOrbitRoomSafeFloor VariableOrbitRoomSafeAdjacent

variable {p q j : ℕ} [Fact p.Prime] [Fact q.Prime]

omit [Fact p.Prime] in
theorem small (big : 32<p) (le : p≤q) (lt : q<2*p) (jp : 0<j)
    (lower : (p-3)/2 ≤ Nat.gcd j (q-1))
    (root : ∃ y : ZMod q, y^j = -1) :
    ∃ t : ℕ, q-1=Nat.gcd j (q-1)*t ∧ (t=2 ∨ t=4) := by
  obtain ⟨t,e⟩ := Nat.gcd_dvd_right j (q-1)
  have hi : t<5 := by
    by_contra! ge
    have := Nat.mul_le_mul lower ge
    omega
  have lo : 0<t := by
    by_contra! no
    rw [show t=0 by omega,mul_zero] at e
    omega
  obtain ⟨y,hy⟩ := root
  have ny : y ≠ 0 := by
    intro z
    rw [z,zero_pow jp.ne'] at hy
    exact (neg_ne_zero.mpr one_ne_zero) hy.symm
  have ht : q-1 ∣ j*t := by
    rw [e]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) dvd_rfl
  let _ : Fact (2<q) := ⟨by omega⟩
  have ev : Even t := by
    apply (neg_one_pow_eq_one_iff_even (R:=ZMod q) ZMod.neg_one_ne_one).mp
    rw [←hy,←pow_mul]
    obtain ⟨b,hb⟩ := ht
    rw [hb,pow_mul,ZMod.pow_card_sub_one_eq_one ny,one_pow]
  obtain ⟨a,ea⟩ := ev
  exact ⟨t,e,by omega⟩

theorem fourth (big : 32<p) (le : p≤q) (lt : q<2*p) (jp : 0<j) (c : ZMod q)
    (eq : ∀ k : ℕ, 1≤k → k<p → sample p q j k = (legendreSym p (k:ℤ):ZMod q)*c)
    (x : ZMod q) (nx : x ≠ 0) : (x^j)^4 = 1 := by
  have lo := VariableOrbitRoomSafeRatio.lower le lt jp c eq
  have h : 0 < (edge p).card := lt_of_lt_of_le (by omega) many
  obtain ⟨k,hk⟩ := card_pos.mp h
  have r := VariableOrbitRoomSafeRatio.power le lt c eq hk
  obtain ⟨t,et,tt⟩ := small big le lt jp lo ⟨_,r⟩
  have ht : q-1 ∣ j*4 := by
    rw [et]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (show t ∣ 4 by rcases tt with rfl|rfl <;> decide)
  obtain ⟨b,hb⟩ := ht
  rw [←pow_mul,hb,pow_mul,ZMod.pow_card_sub_one_eq_one nx,one_pow]

#print axioms small
#print axioms fourth

end Proofs.Beal.VariableOrbitRoomSafeOrder
