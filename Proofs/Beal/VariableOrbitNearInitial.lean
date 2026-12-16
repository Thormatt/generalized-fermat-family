module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # The initial degree cutoff on two scales -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearInitial
variable {t u q : ℕ}

def k (t u : ℕ) : ℕ := t^52 / u^7

theorem small (big : 3≤t) (gt : t^104<q) : 2*k t u+1 < q := by
  apply lt_of_le_of_lt _ gt
  have pos : 0<t^52 := by positivity
  have le : k t u ≤ t^52 := Nat.div_le_self _ _
  calc
    _ ≤ 3*t^52 := by omega
    _ ≤ t^52*t^52 := Nat.mul_le_mul_right _ (big.trans (Nat.le_self_pow (by decide) t))
    _ = _ := by ring

theorem previous (pos : 0<u) (le : u≤t) : t^45 ≤ k t u := by
  apply (Nat.le_div_iff_mul_le (show 0<u^7 by positivity)).mpr
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 7)).trans_eq (by ring)

theorem lower (pos : 0<u) (le : u≤t) : t^52 ≤ 2*k t u*u^7 := by
  have pos' : 0<t := pos.trans_le le
  have first : 1 ≤ k t u := (show 0<t^45 by positivity).trans_le (previous pos le)
  have rem := Nat.mod_lt (t^52) (show 0<u^7 by positivity)
  have eq := Nat.mod_add_div (t^52) (u^7)
  change t^52 % u^7 + u^7 * k t u = t^52 at eq
  calc
    _ ≤ (k t u+1)*u^7 := by rw [add_mul,one_mul,mul_comm (k t u)]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem upper (le : u≤t) : (k t u+1)*u^7 ≤ 2*t^52 := by
  rw [add_mul,one_mul,two_mul]
  refine Nat.add_le_add (Nat.div_mul_le_self _ _) ?_
  rcases t.eq_zero_or_pos with eq|pos
  · simp [eq,Nat.eq_zero_of_le_zero (le.trans_eq eq)]
  exact (Nat.pow_le_pow_left le 7).trans (Nat.pow_le_pow_right pos (by decide))

#print axioms small
#print axioms previous
#print axioms lower
#print axioms upper

end Proofs.Beal.VariableOrbitNearInitial
