module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # A constant split of low and high terms in a column interval

At columns i=a,…,a+2d−1 the relevant indices n=i+pr run through the
d consecutive values r=0,…,d−1 and lie strictly below q for exactly
the first c of these. None meets 0, q or 2q.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeRanges

structure Window (p q a d c : ℕ) : Prop where
  pos : 0<a
  width : 0<d
  first : 0<c
  last : a+2*d≤p
  left : a+2*d+p*c≤q+p
  right : q<a+p*c
  before : a+2*d+p*d≤2*q+p
  after : 2*q<a+p*d

namespace Window
variable {p q a d c i r : ℕ} (w : Window p q a d c)
include w

theorem inside (lo : a ≤ i) (hi : i<a+2*d) : 0 < i ∧ i<p :=
  ⟨w.pos.trans_le lo,hi.trans_le w.last⟩

theorem low (hi : i<a+2*d) (lt : r<c) : i+p*r<q := by
  have h := Nat.mul_le_mul_left p lt
  rw [Nat.mul_succ] at h
  have := w.left
  omega

theorem high (lo : a ≤ i) (ge : c≤r) : q < i+p*r :=
  w.right.trans_le (Nat.add_le_add lo (Nat.mul_le_mul_left p ge))

theorem side (lo : a ≤ i) (hi : i<a+2*d) (r : ℕ) :
    i+p*r≠q ∧ (i+p*r<q ↔ r<c) := by
  rcases lt_or_ge r c with lt|ge
  · have := w.low hi lt
    omega
  have := w.high lo ge
  omega

theorem lower (hi : i<a+2*d) (lt : r<d) : i+p*r<2*q := by
  have h := Nat.mul_le_mul_left p lt
  rw [Nat.mul_succ] at h
  have := w.before
  omega

theorem upper (lo : a ≤ i) : 2*q < i+p*d :=
  w.after.trans_le (Nat.add_le_add_right lo _)

end Window

#print axioms Window.side
#print axioms Window.lower
#print axioms Window.upper

end Proofs.Beal.VariableOrbitSlopeRanges
