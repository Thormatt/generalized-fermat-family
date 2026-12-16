module

public import Proofs.Beal.VariableOrbitBernoulliSign
public import Proofs.Beal.VariableOrbitBernoulliRational
import Mathlib.Tactic

/-! # The short determinant detects exactly the generalized Bernoulli numerators -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliDeterminant
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitBernoulliIntegral (Red)
open VariableOrbitBernoulliRational (generalized reduction)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitSafeParity (signed)
open VariableOrbitProgressionDeterminant (D)
variable {p q r n : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "F" => ZMod q

theorem num {x : ℚ} {y : F} (h : Red q x y) :
    (x.num:F)=y*x.den ∧ (x.den:F)≠0 := by
  have eq : (x.num:ℚ) = x*x.den := (div_eq_iff (by exact_mod_cast x.den_nz)).mp x.num_div_den
  have a := h.mul (Red.natCast x.den)
  rw [←eq] at a
  have e := (Red.intCast x.num).unique a
  refine ⟨e,fun z => ?_⟩
  rw [z,mul_zero,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd] at e
  exact hq.out.ne_one (Nat.eq_one_of_dvd_coprimes x.reduced e
    ((ZMod.natCast_eq_zero_iff _ _).mp z))

theorem nonzero {x : ℚ} {y : F} (h : Red q x y) :
    (¬ (q:ℤ)∣x.num) ↔ y≠0 := by
  obtain ⟨e,ok⟩ := num h
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,e]
  exact ⟨fun t z => t (by rw [z,zero_mul]),fun k => mul_ne_zero k ok⟩

def Regular (p q : ℕ) [Fact p.Prime] : Prop :=
  ∀ n : ℕ, 0<n → n<q → Odd n → ¬ (q:ℤ)∣(generalized p n).num

variable (ne : p≠q) (safe : p=2*r+1) (ro : Odd r) (odd : Odd q)
include ne safe ro

theorem degree (pos : 0<n) (lt : n<q) :
    (¬ (q:ℤ)∣(generalized p n).num) ↔ signed r (row p q n) ≠ 0 := by
  have t := (reduction ne pos lt safe ro).mul (Red.natCast n)
  rw [div_mul_cancel₀ _ (by exact_mod_cast pos.ne')] at t
  have nz : (n:F)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt pos lt)
  rw [nonzero t,mul_ne_zero_iff,and_iff_left nz]

include odd in
theorem criterion {g : F} (hg : IsPrimitiveRoot g (q-1)) :
    (¬ (q:ℤ) ∣ D p odd g) ↔ Regular p q := by
  rw [VariableOrbitBernoulliSign.criterion ne safe ro odd hg,Regular]
  exact ⟨fun h n pos lt o => (degree ne safe ro pos lt).mpr (h n pos lt o),
    fun h n pos lt o => (degree ne safe ro pos lt).mp (h n pos lt o)⟩

#print axioms num
#print axioms degree
#print axioms criterion

end
end Proofs.Beal.VariableOrbitBernoulliDeterminant
