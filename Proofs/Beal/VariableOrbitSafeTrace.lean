module

public import Proofs.Beal.VariableOrbitSafeDegree
public import Proofs.Beal.VariableOrbitProgressionProjection
import Mathlib.Tactic

/-! # An exact trace formula at half conductor degree -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeTrace
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitJacobiAxisFold (score mark)
variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (lt : q<p)
local notation "P" => ZMod p
local notation "F" => ZMod q

def moment (p q : ℕ) [Fact p.Prime] : ZMod q :=
  ∑ t ∈ range q, (t:ZMod q)^2 * (legendreSym p t : ZMod q)

include safe ro lt

theorem sign_term (y : ℕ) (hy : y < p) (t : ℕ) (ht : t<q) :
    mark q r (-(t:P)) y - mark q r (t:P) y =
      -(legendreSym p y:F)*(legendreSym p t:F) := by
  have half : p/2=r := by omega
  have nz (a : ℕ) (ha : a<p) (n : a≠0) : ((a:ℤ):P) ≠ 0 := by
    rw [Int.cast_natCast,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero n) ha
  have pow (a : ℕ) : (a:P)^r=(legendreSym p a:P) := by
    rw [legendreSym.eq_pow,Int.cast_natCast,half]
  rw [mark,mark,ro.neg_pow,pow t,pow y]
  by_cases b : t=0
  · subst t
    simp
  have ne : (1:P) ≠ -1 := by
    intro eq
    have e : (2:P)=0 := by linear_combination eq
    rw [←Nat.cast_two,ZMod.natCast_eq_zero_iff] at e
    exact Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_le_of_lt hq.out.two_le lt) e
  by_cases a : y=0
  · subst y
    rcases legendreSym.eq_one_or_neg_one p (nz t (ht.trans lt) b) with u|u <;> simp [u]
  rcases legendreSym.eq_one_or_neg_one p (nz y hy a) with u|u <;>
    rcases legendreSym.eq_one_or_neg_one p (nz t (ht.trans lt) b) with v|v <;>
      simp [u,v,ne,ne.symm]

theorem formula (y : P) : score q r y = -(legendreSym p y.val:F)*moment p q := by
  rw [score,moment,mul_sum]
  refine sum_congr rfl (fun t ht => ?_)
  have e := sign_term safe ro lt y.val y.val_lt t (mem_range.mp ht)
  rw [ZMod.natCast_zmod_val] at e
  rw [e,mul_left_comm]

theorem criterion : (∃ y : P, score q r y≠0) ↔ moment p q≠0 := by
  constructor
  · rintro ⟨y,h⟩ z
    exact h (by rw [formula safe ro lt,z,mul_zero])
  intro n
  refine ⟨1,?_⟩
  rw [formula safe ro lt,ZMod.val_one]
  simpa using n

#print axioms sign_term
#print axioms formula
#print axioms criterion

end
end Proofs.Beal.VariableOrbitSafeTrace
