module

public import Proofs.Beal.VariableOrbitReverseField
public import Proofs.Beal.VariableOrbitReverseScale
import Mathlib.Tactic

/-! # Primitive-root counts with a squarefree divisor error -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseEstimate
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset ArithmeticFunction
open VariableOrbitReverseMobius (tally roots invert)
open VariableOrbitReverseField (f full discrepancy)
open VariableOrbitReverseScale (mult)
variable {p N B : ℕ} [hp : Fact p.Prime]
local notation "P" => ZMod p

theorem estimate (large : 2<p) (short : N≤p) (pos : 0<B) (small : B≤p)
    (scale : p^2≤B^3) :
    |(tally (range N) (f p) (p-1):ℝ) - (N:ℝ)*(p-1).totient/p| ≤ 2*(B:ℝ)*mult p := by
  have pn : 0<p-1 := by omega
  have tot : (mult p:ℝ) = ∑ d ∈ (p-1).divisors, |(moebius d:ℝ)| := by
    unfold mult
    rw [←VariableOrbitReverseDivisors.exact_sum pn,Nat.cast_sum]
    simp only [Nat.cast_natAbs,Int.cast_abs]
  rw [←full p,invert _ _ pn,invert _ _ pn,mul_sum,Finset.sum_div,←sum_sub_distrib,
    tot,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun d hd => ?_
  have pd := Nat.div_pos (Nat.le_of_dvd pn (Nat.dvd_of_mem_divisors hd))
    (Nat.pos_of_mem_divisors hd)
  have e := discrepancy large short pos small scale pd
  rw [mul_comm (2*(B:ℝ))]
  apply le_trans _ (mul_le_mul_of_nonneg_left e (abs_nonneg (moebius d:ℝ)))
  rw [←abs_mul]
  apply le_of_eq
  congr 1
  ring

theorem positive (large : 16≤p) (bd : 1024^3*(mult p)^6 < p-1) :
    0 < tally (range (p/8)) (f p) (p-1) := by
  obtain ⟨B,pos,sm,lo,hi⟩ := VariableOrbitReverseScale.select large
  have main := VariableOrbitReverseScale.main large bd hi
  have est := estimate (by omega : 2<p) (Nat.div_le_self p 8) pos sm lo
  have strict : 2*(B:ℝ)*mult p < (↑(p/8:ℕ):ℝ)*(p-1).totient/p := by
    rw [lt_div_iff₀ (by positivity : (0:ℝ)<p)]
    exact_mod_cast main
  have l := (abs_lt.mp (est.trans_lt strict)).1
  have h : (0:ℝ)<tally (range (p/8)) (f p) (p-1) := by linarith
  exact_mod_cast h

#print axioms estimate
#print axioms positive

end
end Proofs.Beal.VariableOrbitReverseEstimate
