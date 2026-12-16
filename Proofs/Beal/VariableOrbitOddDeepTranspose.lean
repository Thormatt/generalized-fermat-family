module

public import Proofs.Beal.VariableOrbitOddDeepGeometric
import Mathlib.Tactic

/-! # Summing the reverse row by a ceiling threshold -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepTranspose
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentCarry
open VariableOrbitOddDeepRow (difference)
variable {q a h : ℕ} [hq : Fact q.Prime] {l d : ZMod q}

theorem threshold (hh : 0<h) (b n : ℕ) :
    q*b/h<n ↔ b<(n*h+q-1)/q := by
  have pos := hq.out.pos
  rw [Nat.div_lt_iff_lt_mul hh,show b<(n*h+q-1)/q ↔ b+1≤(n*h+q-1)/q by omega,
    Nat.le_div_iff_mul_le pos,add_mul,one_mul,mul_comm b q]
  omega

theorem portion (hh : 0<h) (g : ℕ → ZMod q) {n : ℕ} (hn : n<q) :
    ∑ b ∈ range h, (if q*b/h<n then g b else 0) =
    ∑ b ∈ range ((n*h+q-1)/q), g b := by
  have le : (n*h+q-1)/q ≤ h := by
    rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hq.out.pos,Nat.succ_mul,mul_comm h q]
    have z := Nat.mul_le_mul_right h hn.le
    omega
  simp_rw [threshold hh,←Finset.sum_filter]
  congr 1
  ext b
  simp only [mem_filter,mem_range]
  omega

theorem transpose (hh : 0<h) (g f : ℕ → ZMod q) :
    ∑ b ∈ range h, g b * (∑ n ∈ Ico 1 q, if q*b/h<n then f n else 0) =
    ∑ n ∈ Ico 1 q, f n * ∑ b ∈ range ((n*h+q-1)/q), g b := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [←mul_sum,←portion hh g (mem_Ico.mp hn).2,mul_sum]
  apply sum_congr rfl
  intro b _
  split <;> ring

theorem tail (nl : l≠0) (na : l^a≠1) (d : ZMod q) (e : span q∣a+1)
    {u : ℕ} (hu : u<q) :
    series a l d (q-1) - series a l d u =
      ∑ n ∈ Ico 1 q, if u<n then -(l^n)*(n:ZMod q)⁻¹ else 0 := by
  rw [←sum_filter,show (Ico 1 q).filter (fun n => u<n) = Ico (u+1) q by
    ext n; simp only [mem_filter,mem_Ico];omega]
  have t := sum_Ico_add' (fun n : ℕ => -(l^n)*(n:ZMod q)⁻¹) u (q-1) 1
  rw [Nat.sub_add_cancel hq.out.one_le] at t
  rw [←t]
  refine Eq.trans (sum_Ico_sub (series a l d) (by omega : u≤q-1)).symm ?_
  apply sum_congr rfl
  intro i hi
  have h := (mem_Ico.mp hi).2
  have z : ((i+1:ℕ):ZMod q) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [difference nl na d e,atom,ite_eq_right z]

#print axioms transpose
#print axioms tail

end
end Proofs.Beal.VariableOrbitOddDeepTranspose
