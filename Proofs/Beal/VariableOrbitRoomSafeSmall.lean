module

public import Proofs.Beal.VariableOrbitRoomSafeFloor
import Mathlib.Tactic

/-! # Obstructions from the initial zero sample when the right prime is smaller -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeSmall
open VariableOrbitRoomSafeFloor
variable {p q j : ℕ} [Fact q.Prime]

theorem cases (big : 32<p) (large : 7≤q) (lt : q<2*p)
    (co : Nat.gcd (p-1) (q-1) = 2) : q<p ∨ p<q ∧ q+2<2*p := by
  have odd := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  have bad : ¬p-1 ∣ q-1 := by
    intro d
    rw [Nat.gcd_eq_left d] at co
    omega
  have neq : q ≠ p := by rintro rfl; exact bad dvd_rfl
  have edge : q+1 ≠ 2*p := by
    intro eq
    exact bad ⟨2,by omega⟩
  obtain ⟨b,hb⟩ := odd
  omega

omit [Fact q.Prime] in
theorem hits (large : 7≤q) (lt : q<p) : ∃ k : ℕ, 1≤k ∧ k<p ∧ mark p q k=1 := by
  let k := p/q+1
  have lo : p < k*q := by
    unfold k
    rw [add_mul,one_mul,mul_comm (p/q)]
    have := Nat.mod_add_div p q
    have := Nat.mod_lt p (by omega : 0<q)
    omega
  have hi : k*q < 2*p := by
    unfold k
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self p q
    omega
  have kp : k<p := by
    by_contra! ge
    rw [mul_comm] at hi
    exact (not_lt_of_ge (Nat.mul_le_mul (show 2≤q by omega) ge)) hi
  refine ⟨k,Nat.succ_pos _,kp,?_⟩
  have one : 1 ≤ k*q/p := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using lo.le)
  have two : k*q/p < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hi
  unfold mark
  omega

theorem zero (j : ℕ) (lt : q<p) : sample p q j 1 = 0 := by
  simp [sample,Nat.div_eq_of_lt lt]

theorem constant (large : 7≤q) (lt : q<p) (c : ZMod q) :
    ¬ ∀ k : ℕ, 1≤k → k<p → sample p q j k = c := by
  intro eq
  have z := eq 1 le_rfl (by omega)
  rw [zero j lt] at z
  obtain ⟨k,m,l,e⟩ := hits large lt
  exact zero_ne_one (z.trans ((eq k m l).symm.trans (one j e)))

theorem mixed [Fact p.Prime] (large : 7≤q) (lt : q<p) (c : ZMod q) :
    ¬ ∀ k : ℕ, 1≤k → k<p → sample p q j k = (legendreSym p (k:ℤ):ZMod q)*c := by
  intro eq
  have z := eq 1 le_rfl (by omega)
  rw [zero j lt,Nat.cast_one,legendreSym.at_one,Int.cast_one,one_mul] at z
  apply constant (j:=j) large lt 0
  intro k m l
  rw [eq k m l,←z,mul_zero]

#print axioms cases
#print axioms constant
#print axioms mixed

end Proofs.Beal.VariableOrbitRoomSafeSmall
