module

public import Proofs.Beal.VariableOrbitReverseEstimate
import Mathlib.Tactic

/-! # Many full generators congruent to two modulo four -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseGenerator
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset Filter
open VariableOrbitReverseField (f)
open VariableOrbitReverseMobius (tally)
open VariableOrbitReverseScale (mult)
variable {p : ℕ} [Fact p.Prime]

def indices (p : ℕ) [Fact p.Prime] :=
  (range ((p+1)/4)).filter fun i => orderOf (f p i)=p-1

theorem small {i : ℕ} (mod : p%4=3) (hi : i ∈ indices p) : 4*i+2<p := by
  have := mem_range.mp (mem_filter.mp hi).1
  omega

theorem order {i : ℕ} (hi : i ∈ indices p) : orderOf (((4*i+2:ℕ):ZMod p))=p-1 := by
  push_cast
  exact (mem_filter.mp hi).2

theorem many (large : 16≤p) (mod : p%4=3) (bd : 1024^3*(mult p)^6 < p-1) :
    (p-1).totient < 8*(indices p).card := by
  obtain ⟨B,pos,sm,lo,hi⟩ := VariableOrbitReverseScale.select large
  have main := VariableOrbitReverseScale.main large bd hi
  have est := VariableOrbitReverseEstimate.estimate (by omega : 2<p)
    (show (p+1)/4≤p by omega) pos sm lo
  have strict : 2*(B:ℝ)*mult p < (↑(p/8:ℕ):ℝ)*(p-1).totient/p := by
    rw [lt_div_iff₀ (by positivity : (0:ℝ)<p)]
    exact_mod_cast main
  have l := (abs_lt.mp (est.trans_lt strict)).1
  have size : (p:ℝ)+8*↑(p/8:ℕ) ≤ 8*↑((p+1)/4:ℕ) := by
    exact_mod_cast (show p+8*(p/8)≤8*((p+1)/4) by omega)
  let J := tally (range ((p+1)/4)) (f p) (p-1)
  have pp : 0<(p:ℝ) := by positivity
  have ge := mul_le_mul_of_nonneg_right size (Nat.cast_nonneg (α:=ℝ) (p-1).totient)
  have goal : ((p-1).totient:ℝ) < 8*(J:ℝ) := by
    field_simp at l
    apply lt_of_mul_lt_mul_right _ pp.le
    unfold J
    linarith
  have eq : J=(indices p).card := by
    unfold J tally indices
    rfl
  rw [eq] at goal
  exact_mod_cast goal

theorem generate (large : 16≤p) (bd : 1024^3*(mult p)^6 < p-1) :
    ∃ s : ℕ, 2*s<p ∧ s%4=2 ∧ orderOf (s:ZMod p)=p-1 := by
  obtain ⟨i,hi⟩ := card_pos.mp (VariableOrbitReverseEstimate.positive large bd)
  obtain ⟨i0,h⟩ := mem_filter.mp hi
  have := mem_range.mp i0
  exact ⟨4*i+2,by omega,by omega,by push_cast;exact h⟩

#print axioms many
#print axioms generate

end
end Proofs.Beal.VariableOrbitReverseGenerator
