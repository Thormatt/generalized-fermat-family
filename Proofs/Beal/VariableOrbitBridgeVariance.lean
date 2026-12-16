module

public import Proofs.Beal.VariableOrbitBridgeParseval
public import Proofs.Beal.VariableOrbitBridgeSieve
import Mathlib.Tactic

/-! # Exact variance over a prime modulus -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeVariance
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitBridgeParseval (transform energy range_sum phase frequency)
open VariableOrbitBridgeSieve (coeff)
variable {p : ℕ} [Fact p.Prime]
local notation "P" => ZMod p

def hits (Q : Finset ℕ) (x : P) : ℝ := #{n ∈ Q | ((n:ℕ):P)=x}

theorem total (Q : Finset ℕ) (A : Finset P) :
    ∑ x ∈ A, hits Q x = (#{n ∈ Q | ((n:ℕ):P)∈A}:ℝ) := by
  unfold hits
  exact_mod_cast (sum_card_fiberwise_eq_card_filter Q A (fun n : ℕ => (n:P)))

theorem eval (Q : Finset ℕ) (a : ℕ) :
    coeff Q (p,a) = transform (hits Q) (a:P) := by
  unfold coeff transform
  rw [← sum_fiberwise Q (fun n : ℕ => (n:P))]
  refine sum_congr rfl fun x hx => ?_
  unfold hits
  rw [Complex.ofReal_natCast,← nsmul_eq_mul,← sum_const (s:=Q.filter fun n : ℕ => (n:P)=x)]
  refine sum_congr rfl fun n hn => ?_
  rw [← (mem_filter.mp hn).2]
  exact phase a n

def V (Q : Finset ℕ) (p : ℕ) : ℝ := ∑ a ∈ Ico 1 p, ‖coeff Q (p,a)‖^2

theorem identity (Q : Finset ℕ) (p : ℕ) [Fact p.Prime] :
    V Q p = p * ∑ x : ZMod p, (hits Q x - (Q.card:ℝ)/p)^2 := by
  have pos : 0<p := NeZero.pos _
  have hi : range p = insert 0 (Ico 1 p) := by
    ext n
    simp only [mem_range,mem_insert,mem_Ico]
    omega
  have h := energy (hits Q : ZMod p → ℝ)
  rw [← range_sum,hi,sum_insert (by simp)] at h
  have count : ∑ x : ZMod p, hits Q x = Q.card := by simpa using total Q (univ : Finset (ZMod p))
  have zero : transform (hits Q) (0:ZMod p) = Q.card := by
    unfold transform
    simp only [zero_mul,AddChar.map_zero_eq_one,mul_one,← Complex.ofReal_sum,count,
      Complex.ofReal_natCast]
  rw [Nat.cast_zero,zero,Complex.norm_natCast] at h
  simp only [← eval] at h
  have pp : (p:ℝ)≠0 := by positivity
  have corr : (p:ℝ) * (∑ x : ZMod p, (hits Q x - (Q.card:ℝ)/p)^2) =
      p * (∑ x : ZMod p, hits Q x^2) - (Q.card:ℝ)^2 := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,count,sum_const,
      card_univ,ZMod.card,nsmul_eq_mul]
    field_simp
    ring
  rw [corr]
  unfold V
  linarith

#print axioms identity

end
end Proofs.Beal.VariableOrbitBridgeVariance
