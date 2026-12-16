module

public import Proofs.Beal.VariableOrbitPairReplace
import Mathlib.Tactic

/-! # Uniform relative errors at each exact order and at the odd-order subgroup -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairApprox
noncomputable section

open Finset
open scoped Classical
open VariableOrbitPairExact (group samples subgroup full)
open VariableOrbitPairResidue (spread)
open VariableOrbitPairReplace (restore base scale one)
set_option maxHeartbeats 1400000

variable {X v p : ℕ} [hp : Fact p.Prime]
local notation "P" => ZMod p
local notation "U" => (ZMod p)ˣ

theorem cardinal {d : ℕ} (pos : 0<d) (dv : d ∣ p-1) :
    (↑(group p d) : Set U).toFinset.card = d := by
  rw [←subgroup pos,←VariableOrbitReverseMobius.split _ _ _ pos]
  refine Eq.trans (sum_congr rfl fun i hi => full ((Nat.dvd_of_mem_divisors hi).trans dv)) ?_
  exact Nat.sum_totient _

theorem odd_iff {d : ℕ} (od : Odd d) (pow : ∃ e : ℕ, p-1 = 2^e*d) (x : P) :
    Odd (orderOf x) ↔ x^d=1 := by
  rw [←orderOf_dvd_iff_pow_eq_one]
  refine ⟨fun h => ?_,od.of_dvd_nat⟩
  have nz : x≠0 := by
    rintro rfl
    simp at h
  obtain ⟨e,eq⟩ := pow
  have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [eq] at dv
  exact (h.coprime_two_right.pow_right e).dvd_of_dvd_mul_left dv

variable (Q : Finset ℕ) (pr : ∀ q ∈ Q, q.Prime)
    (big : 2≤v) (size : v^32 ≤ X) (many : X ≤ v*Q.card)
    (small : spread Q p ≤ ((X:ℝ)/v^5)^4)
include pr big size many small

theorem exact_order (few : (p-1).divisors.card ≤ v) {d : ℕ} (dvd : d ∣ p-1) :
    |(#{n ∈ Q | orderOf ((n:ℕ):P)=d}:ℝ) - (d.totient:ℝ)*((Q.card:ℝ)/((p-1:ℕ):ℝ))| ≤
      2*Q.card/(v:ℝ)^3 := by
  have pp := Nat.sub_pos_of_lt hp.out.one_lt
  rw [mul_div_assoc]
  refine restore Q pp ((Nat.totient_le _).trans (Nat.le_of_dvd pp dvd))
    (one Q big size many (by decide)) ?_
  exact (VariableOrbitPairExact.bound Q pr (by positivity) small dvd).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) (by positivity)).trans (scale Q big many))

theorem roots {d : ℕ} (pos : 0<d) (dv : d ∣ p-1) :
    |(#{n ∈ Q | ((n:ℕ):P)^d=1}:ℝ) - (d:ℝ)*((Q.card:ℝ)/((p-1:ℕ):ℝ))| ≤
      2*Q.card/(v:ℝ)^4 := by
  have pp := Nat.sub_pos_of_lt hp.out.one_lt
  rw [mul_div_assoc]
  refine restore Q pp (Nat.le_of_dvd pp dv) (one Q big size many (by decide)) ?_
  refine le_trans ?_ (base Q big many)
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 4≠0)).mp
  rw [←abs_pow,abs_of_nonneg (by positivity)]
  have h := VariableOrbitPairResidue.bound Q pr (group p d)
  rw [←samples Q pos,cardinal pos dv] at h
  exact h.trans small

theorem odd {d : ℕ} (pos : 0<d) (dv : d ∣ p-1)
    (od : Odd d) (pow : ∃ e : ℕ, p-1=2^e*d) :
    |(#{n ∈ Q | Odd (orderOf ((n:ℕ):P))}:ℝ) - (d:ℝ)*((Q.card:ℝ)/((p-1:ℕ):ℝ))| ≤
      2*Q.card/(v:ℝ)^4 := by
  have eq : {n ∈ Q | Odd (orderOf ((n:ℕ):P))} = {n ∈ Q | ((n:ℕ):P)^d=1} := by
    ext n
    simp only [mem_filter,odd_iff od pow]
  rw [eq]
  exact roots Q pr big size many small pos dv

#print axioms exact_order
#print axioms roots
#print axioms odd

end
end Proofs.Beal.VariableOrbitPairApprox
