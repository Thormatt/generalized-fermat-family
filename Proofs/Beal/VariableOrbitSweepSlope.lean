module

public import Proofs.Beal.VariableOrbitSweepSlopeSparse
import Mathlib.Tactic

/-! # A single loop over the prime residue field for the slope test

The zeroth bucket fixes the lift. The remaining buckets are evaluated
only when the lifted slope is nontrivial and passes a homogeneous test.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepSlope
open Polynomial VariableSlope VariableAwaySlope VariableCrossBuckets
open VariableOrbitSweepSlopeNat VariableOrbitSweepSlopeSparse
set_option maxHeartbeats 1300000

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

def hit (p q t : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 => folded p q t n != 0 || hit p q t n

def test (p q a : ℕ) : Bool :=
  let t := candidate p q a
  good q t || !(possible p q 0 t || possible p q 1 t) || hit p q t p

def check (p q : ℕ) := every (test p q) q

theorem each {f : ℕ → Bool} {n a : ℕ} (ok : every f n) (lt : a<n) : f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at ok
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with r|r
    · exact r.symm ▸ ok.1
    exact ih ok.2 r

noncomputable section
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "R" => ZMod (q^2)

theorem miss (h : q≠p) (t : ℕ)
    (hd : cyclotomic p R ∣ crossDifference q 1 t) :
    ∀ n ≤ p, hit p q t n=false := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have z := (body (q:=q) t (show n<p by omega)).trans (bucket_zero h hd n)
    rw [ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,folded,Nat.mod_mod] at z
    rw [hit,ih (by omega),folded,z]
    rfl

theorem normalized (h : q≠p) (po : Odd p) (ok : check p q) : Normalized p q := by
  intro t hd valid
  obtain ⟨a,lt,eq⟩ := VariableOrbitSweepSlopeLift.lift h po (bucket_zero h hd 0)
  have e : t = (candidate p q a:R) := eq.trans (value a).symm
  rw [e] at hd valid ⊢
  have possible' : possible p q 0 (candidate p q a) || possible p q 1 (candidate p q a) := by
    rw [Bool.or_eq_true]
    exact valid.imp (possible_of _ _ _ _) (possible_of _ _ _ _)
  have passed := each (f:=test p q) ok lt
  simp only [test,possible',Bool.not_true,Bool.or_false,miss h _ hd p le_rfl] at passed
  exact allowed _ _ passed

theorem sound (h : q≠p) (po : Odd p) (odd : Odd q) (ok : check p q) : Sound p q :=
  VariableAwaySlope.sound (normalized h po ok) odd

#print axioms normalized
#print axioms sound

end
end Proofs.Beal.VariableOrbitSweepSlope
