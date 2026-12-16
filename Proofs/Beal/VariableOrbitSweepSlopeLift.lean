module

public import Proofs.Beal.VariableAwaySlope
import all Proofs.Beal.VariableSlope
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic

/-! # The zeroth folded coefficient determines the lift of a slope

Interior binomial coefficients are divisible by q. At the ends only the
term t−t^q can appear in bucket zero when p is odd and distinct from q.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepSlopeLift
open Finset VariableCrossBuckets VariableSlope
noncomputable section
set_option maxHeartbeats 1300000

theorem range_eq {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    sumRange f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange,ih,sum_range_succ]

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "R" => ZMod (q^2)

def term (p q : ℕ) (t : ZMod (q^2)) (k : ℕ) : ZMod (q^2) :=
  (if k%p=0 then (q.choose k : ZMod (q^2))*(t^(k+1)-t^(q-k)) else 0) +
  (if (k+q)%p=0 then (q.choose k : ZMod (q^2))*(t^k-t^(q-k+1)) else 0)

theorem split (h : q≠p) (po : Odd p) (t : R) :
    bucket p q t 0 = t-t^q + ∑ k ∈ Ico 1 q, term p q t k := by
  have n : q%p≠0 := by
    rw [Ne,←Nat.dvd_iff_mod_eq_zero,Nat.prime_dvd_prime_iff_eq hp.out hq.out]
    exact h.symm
  have n2 : (q+q)%p≠0 := by
    rw [Ne,←Nat.dvd_iff_mod_eq_zero,←two_mul,hp.out.dvd_mul]
    intro d
    rcases d with a|a
    · have := hp.out.odd_iff.mp po
      have := Nat.le_of_dvd (by decide : 0<2) a
      omega
    exact n (Nat.dvd_iff_mod_eq_zero.mp a)
  change sumRange (term p q t) (q+1) = _
  rw [range_eq,sum_range_succ,←sum_range_add_sum_Ico _ hq.out.one_le,sum_range_one]
  have a : term p q t 0=t-t^q := by simp [term,n]
  have b : term p q t q=0 := by simp [term,n,n2]
  rw [a,b,add_zero]

variable {t u : ZMod (q^2)}

omit hp in
private theorem interior (eq : red q t=red q u) {k : ℕ} (hk : k ∈ Ico 1 q) :
    term p q t k = term p q u k := by
  obtain ⟨pos,lt⟩ := mem_Ico.mp hk
  have div := hq.out.dvd_choose_self (show k≠0 by omega) lt
  obtain ⟨b,hb⟩ := div
  have fixed (i j : ℕ) :
      (q.choose k:R)*(t^i-t^j)=(q.choose k:R)*(u^i-u^j) := by
    rw [hb,Nat.cast_mul,←sub_eq_zero,←mul_sub,mul_comm (q:R),mul_assoc,red_zero.mpr
      (show red q ((t^i-t^j)-(u^i-u^j))=0 by rw [map_sub,map_sub,map_sub,
        map_pow,map_pow,map_pow,map_pow,eq,sub_self]),mul_zero]
  rw [term,term,fixed,fixed]

private theorem difference (h : q≠p) (po : Odd p) (eq : red q t=red q u) :
    bucket p q t 0 - bucket p q u 0 = t-u := by
  have e : (∑ k ∈ Ico 1 q, term p q t k) = ∑ k ∈ Ico 1 q, term p q u k :=
    sum_congr rfl (fun _ hk => interior eq hk)
  rw [split h po,split h po,e,pow_eq eq]
  ring

theorem lift (h : q≠p) (po : Odd p) (z : bucket p q t 0=0) :
    ∃ a : ℕ, a<q ∧ t=(a:R)-bucket p q a 0 := by
  let a := (red q t).val
  have eq : red q t = red q (a:R) := by rw [map_natCast];exact (ZMod.natCast_zmod_val _).symm
  have b := difference h po eq
  rw [z] at b
  exact ⟨a,ZMod.val_lt _,by linear_combination -b⟩

#print axioms difference
#print axioms lift

end
end Proofs.Beal.VariableOrbitSweepSlopeLift
