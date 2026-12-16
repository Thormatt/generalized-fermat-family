module

public import Proofs.Beal.VariableOrbitRoomSafeAdjacent
import Mathlib.Tactic

/-! # A single-step block witnesses a power outside the fourth roots of unity -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeUnit
open VariableOrbitRoomSafeFloor VariableOrbitRoomSafeAdjacent

variable {p q k j : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem sign (q : ℕ) (lo : 1≤k) (hi : k<p) :
    (legendreSym p (k:ℤ):ZMod q) = 1 ∨ (legendreSym p (k:ℤ):ZMod q) = -1 := by
  have ne : ((k:ℤ):ZMod p) ≠ 0 := by rw [Int.cast_natCast]; exact nz lo hi
  rcases legendreSym.eq_one_or_neg_one p ne with a|a <;> simp [a]

omit [Fact p.Prime] in
theorem unit {x y z : ZMod q} (large : 32<q) (eq : y=x+z)
    (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) : z^4 ≠ 1 := by
  have ne : (16:ZMod q) ≠ 1 := by
    intro e
    have h : (16:ℕ)=(1:ℕ) := distinct (by omega : 16<q) (by omega : 1<q)
      (by norm_num; exact e)
    omega
  have hz : z=y-x := by rw [eq]; ring
  rw [hz]
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num at hz ⊢ <;> tauto

omit [Fact p.Prime] in
theorem change (big : 32<p) (le : p≤q) (short : q+2<2*p) (j : ℕ) :
    ∃ k : ℕ, 1≤k ∧ k+1<p ∧ ∃ x : ZMod q, x ≠ 0 ∧
    sample p q j (k+1) = sample p q j k + x^j := by
  obtain ⟨k,lo,hi,h⟩ := exists_single big le short
  refine ⟨k,lo,hi,_,?_,single j h⟩
  exact nz (Nat.succ_pos _) (h ▸ below (by omega : 0<q) hi)

theorem witness (big : 32<p) (le : p≤q) (short : q+2<2*p) (c : ZMod q)
    (eq : ∀ k : ℕ, 1≤k → k<p → sample p q j k = (legendreSym p (k:ℤ):ZMod q)*c) :
    ∃ x : ZMod q, x ≠ 0 ∧ (x^j)^4 ≠ 1 := by
  have ce := eq 1 le_rfl (by omega)
  rw [one j (first (by omega) le (by omega)),Nat.cast_one,legendreSym.at_one,
    Int.cast_one,one_mul] at ce
  obtain ⟨k,lo,hi,x,nx,hx⟩ := change big le short j
  refine ⟨x,nx,unit (by omega) hx ?_ ?_⟩
  · rw [eq k lo (by omega),← ce,mul_one]
    exact sign q lo (by omega)
  rw [eq _ (by omega) hi,← ce,mul_one]
  exact sign q (by omega) hi

#print axioms change
#print axioms witness

end Proofs.Beal.VariableOrbitRoomSafeUnit
