module

public import Proofs.Beal.VariableOrbitOddMomentBlock
import Mathlib.Tactic

/-! # Finite residue tests for the first Jacobi moment -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentPeriod
open Finset VariableOrbitOddMomentCarry VariableOrbitOddMomentPower
open VariableOrbitOddMomentFloor VariableOrbitOddMomentBlock

noncomputable section
set_option maxHeartbeats 900000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {l d : ZMod q}

def reduced (f : ℕ → ZMod q) (b k : ℕ) :=
  ∑ i ∈ Ico 1 k, pre f ((b*i/k)%span q)

theorem anti_row (nl : l≠0) (d : ZMod q) (p : ℕ) :
    Anti p (row (p%span q) l d) :=
  fun _ hi => anti nl d (Nat.mod_modEq p _).symm (mem_Ico.mp hi).2.le

theorem cut_reduced (lt : q<p) (large : 2<q) (nl : l≠0) (hl : l≠1)
    (h : Test p (row (p%span q) l d))
    {b k : ℕ} (pos : 0<k) (hk : k.Coprime p) (eq : p ≡ b [MOD k*span q]) :
    reduced (row (p%span q) l d) b k = 0 := by
  refine Eq.trans ?_ (cut_zero large (anti_row nl d p) h lt pos hk)
  apply sum_congr rfl
  intro i _
  have e : p*i/k%span q = b*i/k%span q := by
    rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self]
    exact congrArg (· / k) (eq.mul_right i)
  rw [cut_mod nl hl (p%span q) d (p*i/k),e]

theorem first_reduced (c : 0 < p%span q) (nl : l≠0) (hl : l≠1)
    (h : Test p (row (p%span q) l d)) :
    first (row (p%span q) l d) (p%span q-1)=0 := by
  have e := initial nl hl h
  have t : p-1 ≡ p%span q-1 [MOD span q] :=
    (Nat.mod_modEq p (span q)).symm.sub hp.out.pos c (Nat.ModEq.refl _)
  rw [show (p-1)%span q=p%span q-1 from
    Eq.trans t (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt p (span_pos q))))] at e
  exact e

omit hq in
theorem subcase (a : ℕ) (lt : a<p) (dv : a ∣ span q) (big : 1<a) :
    (p%span q)%a ≠ 0 := by
  rw [Nat.mod_mod_of_dvd p dv]
  rw [Ne,←Nat.dvd_iff_mod_eq_zero]
  exact fun h =>
    lt.ne ((hp.out.eq_one_or_self_of_dvd _ h).resolve_left big.ne')

theorem param (p L m : ℕ) : p ≡ p%L+L*(p/L%m) [MOD L*m] := by
  have e := (Nat.mod_modEq (p/L) m).symm.mul_left' L
  conv_lhs => rw [←Nat.mod_add_div p L]
  exact e.add_left (p%L)

#print axioms cut_reduced
#print axioms first_reduced
#print axioms param

end
end Proofs.Beal.VariableOrbitOddMomentPeriod
