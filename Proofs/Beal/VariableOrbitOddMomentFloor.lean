module

public import Proofs.Beal.VariableOrbitOddMomentLinear
import Mathlib.Tactic

/-! # Reading multiplicative moments by cuts at rational points -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentFloor
open Finset VariableOrbitOddMomentPower VariableOrbitOddMomentFold
noncomputable section
set_option maxHeartbeats 900000

variable {p q k : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def pre (f : ℕ → ZMod q) (m : ℕ) : ZMod q := ∑ i ∈ Ico 1 (m+1), f i

def first (f : ℕ → ZMod q) (m : ℕ) : ZMod q :=
  pre (fun i => (i:ZMod q)*f i) m

def cuts (f : ℕ → ZMod q) (m k : ℕ) : ZMod q :=
  ∑ j ∈ Ico 1 k, pre f (m*j/k)

def Anti (p : ℕ) (f : ℕ → ZMod q) : Prop :=
  ∀ i ∈ Ico 1 p, f (p-i)= -f i

variable {f : ℕ → ZMod q}

omit hp in
theorem zero (hl : 2<q) (h : Anti p f) : ∑ i ∈ Ico 1 p, f i = 0 := by
  have eq := reflect f p
  rw [sum_congr rfl h,sum_neg_distrib] at eq
  have nz : (2:ZMod q) ≠ 0 := by
    rw [←Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hl
  apply (mul_eq_zero.mp _).resolve_left nz
  rw [two_mul]
  exact eq_neg_iff_add_eq_zero.mp eq

theorem start (h : Test p f) : first f (p-1) = 0 := by
  have a := h 1 (Nat.coprime_one_left _)
  rw [first,pre,Nat.sub_add_cancel hp.out.one_lt.le]
  refine Eq.trans ?_ a
  apply sum_congr rfl
  intro i hi
  rw [one_mul,Nat.mod_eq_of_lt (mem_Ico.mp hi).2]

theorem split {n : ℕ} (hn : n ∈ Ico 1 p) (pos : 0 < k) (hk : k.Coprime p) :
    (Ico 1 k).filter (fun j => p*j/k < n) = Ico 1 (k*n/p+1) := by
  have u : k*n/p < k := (Nat.div_lt_iff_lt_mul hp.out.pos).mpr
    (Nat.mul_lt_mul_of_pos_left (mem_Ico.mp hn).2 pos)
  have v : ¬p∣k*n := fun h =>
    Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hn).1 (mem_Ico.mp hn).2
      (hk.symm.dvd_of_dvd_mul_left h)
  ext j
  rw [mem_filter,mem_Ico,mem_Ico,Nat.div_lt_iff_lt_mul pos,Nat.lt_succ_iff]
  have e : j ≤ k*n/p ↔ p*j ≤ k*n := by rw [Nat.le_div_iff_mul_le hp.out.pos,mul_comm j]
  have ne : p*j ≠ k*n := fun h => v ⟨j,h.symm⟩
  rw [mul_comm n k]
  omega

theorem end_sum (hl : 2<q) (anti : Anti p f) (pos : 0<k)
    {j : ℕ} (hj : j ∈ Ico 1 k) :
    ∑ n ∈ Ico 1 p, (if p*j/k<n then f n else 0) = -pre f (p*j/k) := by
  have u : p*j/k<p := (Nat.div_lt_iff_lt_mul pos).mpr
    (Nat.mul_lt_mul_of_pos_left (mem_Ico.mp hj).2 hp.out.pos)
  have nz := Nat.zero_le (p*j/k)
  have h : (Ico 1 p).filter (fun n => p*j/k<n) = Ico (p*j/k+1) p := by
    ext n
    simp only [mem_filter,mem_Ico]
    omega
  rw [←sum_filter,h,eq_neg_iff_add_eq_zero,add_comm,pre,
    sum_Ico_consecutive f (by omega) u,zero hl anti]

theorem segments (hl : 2<q) (anti : Anti p f) (pos : 0<k) (hk : k.Coprime p) :
    ∑ n ∈ Ico 1 p, ((↑(k*n/p):ZMod q) * f n) = -cuts f p k := by
  have h {n : ℕ} (hn : n ∈ Ico 1 p) :
      (↑(k*n/p):ZMod q)*f n = ∑ j ∈ Ico 1 k, (if p*j/k<n then f n else 0) := by
    rw [←sum_filter,split hn pos hk,sum_const,Nat.card_Ico,Nat.add_sub_cancel,nsmul_eq_mul]
  rw [sum_congr rfl (fun n hn => h hn),sum_comm,cuts,←sum_neg_distrib]
  exact sum_congr rfl (fun _ hj => end_sum hl anti pos hj)

theorem cut_zero (hl : 2<q) (anti : Anti p f) (h : Test p f)
    (lt : q<p) (pos : 0<k) (hk : k.Coprime p) : cuts f p k = 0 := by
  have e (n : ℕ) :
      (↑(k*n%p):ZMod q)*f n =
      k*((n:ZMod q)*f n)-p*((↑(k*n/p):ZMod q)*f n) := by
    have eq := congrArg (Nat.cast : ℕ → ZMod q) (Nat.mod_add_div (k*n) p)
    simp only [Nat.cast_add,Nat.cast_mul] at eq
    linear_combination f n * eq
  have h0 := h k hk
  have h1 := start h
  rw [first,pre,Nat.sub_add_cancel hp.out.one_lt.le] at h1
  simp only [moment,e,sum_sub_distrib,←mul_sum,segments hl anti pos hk,h1,
    mul_zero,mul_neg,sub_neg_eq_add,zero_add] at h0
  exact (mul_eq_zero.mp h0).resolve_left (VariableOrbitOddMomentLinear.p_ne lt)

#print axioms start
#print axioms segments
#print axioms cut_zero

end
end Proofs.Beal.VariableOrbitOddMomentFloor
