module

public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # A normalized binomial quotient and its harmonic residue -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionHarmonic
open Finset
noncomputable section
set_option maxHeartbeats 1100000

def harmonic (q t : ℕ) : ZMod q := ∑ k ∈ Ico 1 (t+1), (k:ZMod q)⁻¹

def tile (q t : ℕ) : ℤ := ∑ k ∈ Ico 1 (t+1), (-1:ℤ)^k * (q.choose k / q : ℕ)

variable {q t : ℕ} [hq : Fact q.Prime]

theorem step (lt : t+1 < q) :
    (q:ℤ)*(tile q (t+1)-tile q t) = (-1:ℤ)^(t+1)*q.choose (t+1) := by
  rw [tile,sum_Ico_succ_top (by omega : 1 ≤ t+1),tile,add_sub_cancel_left,
    mul_left_comm,←Nat.cast_mul,Nat.mul_div_cancel' (hq.out.dvd_choose_self (by omega) lt)]

theorem closed (lt : t<q) :
    1+(q:ℤ)*tile q t = (-1:ℤ)^t * (q-1).choose t := by
  induction t with
  | zero => simp [tile]
  | succ t ih =>
    have a := step lt
    rw [Nat.choose_succ_right _ _ hq.out.pos,Nat.cast_add,pow_succ] at a
    rw [pow_succ]
    linear_combination a + ih (by omega)

theorem last (odd : Odd q) : tile q (q-1) = 0 := by
  have h := closed (show q-1<q from Nat.sub_lt hq.out.pos one_pos)
  have even : Even (q-1) := by
    obtain ⟨k,e⟩ := odd
    exact ⟨k,by omega⟩
  rw [even.neg_pow,one_pow,Nat.choose_self,Nat.cast_one,one_mul,add_eq_left] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hq.out.ne_zero)

theorem scaled (lt : t+1<q) :
    (tile q (t+1) - tile q t)*((t+1:ℕ):ℤ) = -(1+(q:ℤ)*tile q t) := by
  have a := Nat.add_one_mul_choose_eq (q-1) t
  rw [Nat.sub_add_cancel hq.out.one_le] at a
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q:ℤ) ≠ 0)
  rw [←mul_assoc,step lt,mul_assoc,←Nat.cast_mul,←a,Nat.cast_mul,pow_succ,
    closed (by omega : t<q)]
  ring

theorem reduction (lt : t<q) : (tile q t:ZMod q) = -harmonic q t := by
  induction t with
  | zero => simp [tile,harmonic]
  | succ t ih =>
    have a := congrArg (Int.castRingHom (ZMod q)) (scaled lt)
    simp only [map_mul,map_sub,map_neg,map_add,map_one,map_natCast,ZMod.natCast_self,
      zero_mul,add_zero,Int.coe_castRingHom] at a
    have nz : ((t+1:ℕ):ZMod q)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) lt
    rw [harmonic,sum_Ico_succ_top (by omega : 1 ≤ t+1)]
    rw [ih (by omega),harmonic] at a
    apply mul_right_cancel₀ nz
    rw [neg_mul,add_mul,inv_mul_cancel₀ nz]
    linear_combination a

#print axioms closed
#print axioms last
#print axioms reduction

end
end Proofs.Beal.VariableOrbitProgressionHarmonic
