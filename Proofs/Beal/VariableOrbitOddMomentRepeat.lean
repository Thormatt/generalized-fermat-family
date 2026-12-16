module

public import Proofs.Beal.VariableOrbitOddMomentZero
import Mathlib.Tactic

/-! # Congruences in the grid parameters -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentRepeat
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentGrid
variable {q m j h a c b d A E x y : ℕ}
local notation "Q" => (q-1)
local notation "B" => (m*(q-1))

theorem lower (pos : 1<q) (hj : j<m) (r : ℕ) : j+1 ≤ r+B := by
  have : m ≤ B := Nat.le_mul_of_pos_right m (by omega)
  omega

theorem offset_mod (pos : 1<q) (e : Bool) (hj : j<m)
    (ha : a ≡ c [MOD B]) (hb : b ≡ d [MOD B]) :
    offset q e a m j b ≡ offset q e c m j d [MOD Q] := by
  have div (r s : ℕ) (eq : r ≡ s [MOD B]) : r/m ≡ s/m [MOD Q] := by
    rw [Nat.ModEq,←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self]
    exact congrArg (· /m) eq
  cases e
  · exact div _ _ (((ha.mul hb).add_right B).sub (lower pos hj _) (lower pos hj _)
      (Nat.ModEq.refl _))
  exact div _ _ ((ha.mul hb).add_right j)

theorem v_mod (pos : 1<q) (s : Bool) (u : ℕ)
    (h : A ≡ E [MOD Q]) (k : x ≡ y [MOD Q]) :
    v q s A u x = v q s E u y := by
  have l (r n : ℕ) : n%Q ≤ r+Q := by have := Nat.mod_lt n (by omega : 0<Q); omega
  cases s
  · exact ((k.add_right 1).add_right Q).sub (l _ _) (l _ _)
      ((show (u*A)%Q ≡ (u*E)%Q [MOD Q] from by
        rw [show (u*A)%Q=(u*E)%Q from h.mul_left u]))
  exact ((h.mul_left (u+1)).add_right Q).sub (l _ _) (l _ _)
    (show x%Q ≡ y%Q [MOD Q] from by rw [show x%Q=y%Q from k])

theorem term_mod (pos : 1<q) (P : ℕ → ZMod q) (s : Bool) (u : ℕ)
    (h : A ≡ E [MOD Q]) (k : x ≡ y [MOD Q]) :
    term q P s A u x = term q P s E u y := by
  simp only [term,v_mod pos s u h k,V,show A%Q=E%Q from h]

def cell (q : ℕ) (P : ℕ → ZMod q) (s e : Bool) (A a m h b : ℕ) :=
  term q P s A (h/m) (offset q e a m (h/q) b)

theorem cell_mod (pos : 1<q) (P : ℕ → ZMod q) (s e : Bool) (lh : h<q*m)
    (he : A ≡ E [MOD Q]) (ha : a ≡ c [MOD B]) (hb : b ≡ d [MOD B]) :
    cell q P s e A a m h b = cell q P s e E c m h d :=
  term_mod pos P s _ he (offset_mod pos e
    ((Nat.div_lt_iff_lt_mul (by omega : 0<q)).mpr (by rwa [mul_comm])) ha hb)

#print axioms cell_mod

end
end Proofs.Beal.VariableOrbitOddMomentRepeat
