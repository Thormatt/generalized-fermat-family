module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-! # Reciprocal signs and a single exceptional factor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPrimeSigns

variable {p l ℓ q : ℕ}

theorem flip [Fact p.Prime] [hlp : Fact l.Prime] (hp : p%4=3) (hl : l≠2) :
    legendreSym p l = legendreSym l (-(p:ℤ)) := by
  have hl' := (Nat.Prime.mod_two_eq_one_iff_ne_two hlp.out).mpr hl
  have e : (-1:ℤ)^(p/2)= -1 :=
    (ZMod.χ₄_eq_neg_one_pow (n:=p) (by omega)).symm.trans (ZMod.χ₄_nat_three_mod_four hp)
  rw [legendreSym.quadratic_reciprocity' hl (show p≠2 by omega),
    mul_comm (l/2) (p/2),pow_mul,e,legendreSym.at_neg hl,ZMod.χ₄_eq_neg_one_pow hl']

theorem two [Fact p.Prime] (hp : p%8=7) : legendreSym p (2:ℕ)=1 := by
  rw [Nat.cast_ofNat,legendreSym.at_two (show p≠2 by omega),ZMod.χ₈_nat_eq_if_mod_eight,
    ite_eq_right (show p%2≠0 by omega),ite_eq_left (Or.inr hp)]

theorem ordinary [Fact p.Prime] (pr : ∀ i : ℕ, i.Prime → i < q → i≠ℓ → legendreSym p i=1)
    (i : ℕ) (pos : 0 < i) (lt : i < q) (avoid : ¬ ℓ∣i) : legendreSym p i=1 := by
  induction i using Nat.recOnMul with
  | zero => omega
  | one => rw [Nat.cast_one,legendreSym.at_one]
  | prime i hi => exact pr i hi lt (fun e => avoid (e ▸ dvd_refl i))
  | mul a b ia ib =>
    have ha : 0 < a := Nat.pos_of_mul_pos_right pos
    have hb : 0<b := Nat.pos_of_mul_pos_left pos
    rw [Nat.cast_mul,legendreSym.mul,
      ia ha (lt_of_le_of_lt (Nat.le_mul_of_pos_right a hb) lt)
        (fun d => avoid (dvd_mul_of_dvd_left d b)),
      ib hb (lt_of_le_of_lt (Nat.le_mul_of_pos_left b ha) lt)
        (fun d => avoid (dvd_mul_of_dvd_right d a)),one_mul]

/-- Below twice the exceptional prime no other positive multiple can occur. -/
theorem extend [Fact p.Prime] (hi : q < 2*ℓ) (special : legendreSym p ℓ= -1)
    (pr : ∀ i : ℕ, i.Prime → i < q → i≠ℓ → legendreSym p i=1)
    (i : ℕ) (pos : 0 < i) (lt : i < q) :
    legendreSym p i = if i=ℓ then -1 else 1 := by
  split
  · subst i
    exact special
  next ne =>
    apply ordinary pr i pos lt
    rintro ⟨m,rfl⟩
    have b : m < 2 := (Nat.mul_lt_mul_left (show 0 < ℓ by omega)).mp
      (by rw [mul_comm ℓ 2]; exact lt.trans hi)
    have a : 0 < m := Nat.pos_of_mul_pos_left pos
    rw [show m=1 by omega,mul_one] at ne
    exact ne rfl

#print axioms flip
#print axioms two
#print axioms ordinary
#print axioms extend
end Proofs.Beal.VariableOrbitPrimeSigns
