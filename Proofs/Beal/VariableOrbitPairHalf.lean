module

public import Proofs.Beal.VariableOrbitPairThirdGuest
import Mathlib.Tactic

/-! # A common lower bound for every exact order with small index -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairHalf
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical Topology
open VariableOrbitNearRoot (u large lower scale)
open VariableOrbitPlaneBox (space primes)
open VariableOrbitPairUniform (Sample)
open VariableOrbitPairSparse (Sound Ready)
open VariableOrbitPairJoint (Distributed)
open VariableOrbitPlaneThin (Clean)
open VariableOrbitNearFraction (EarlyFail)
open VariableOrbitCancelDensity (Pass)
open VariableOrbitMassPairs (Good)
variable {X v K M N s r i d p : ℕ} {P Q : Finset ℕ} {ε : ℝ}
variable [NeZero M] [NeZero N]
set_option maxHeartbeats 2400000

theorem count (pos : 0<d) : d ≤ d.divisors.card*d.totient := calc
  _ = ∑ a ∈ d.divisors, a.totient := (Nat.sum_totient d).symm
  _ ≤ ∑ _a ∈ d.divisors, d.totient := by
    refine sum_le_sum fun a ha => Nat.le_of_dvd (Nat.totient_pos.mpr pos) ?_
    exact Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp ha).1
  _ = _ := by rw [sum_const,smul_eq_mul]

theorem lower_order [Fact p.Prime] (big : 8 ≤ v) (few : (p-1).divisors.card ≤ v)
    (eqn : p-1 = i*d) (small : i≤v) (ok : Distributed v Q p) :
    3*Q.card ≤ 4*v^2 * #{n ∈ Q | orderOf ((n:ℕ):ZMod p)=d} := by
  have pp := (Fact.out (p:=p.Prime)).two_le
  have b : 0<p-1 := by omega
  have dp : 0<d := Nat.pos_of_ne_zero fun h => by simp [h] at eqn;omega
  have dv : d∣p-1 := by rw [eqn];exact dvd_mul_left _ _
  have le : d.divisors.card ≤ v := by
    refine le_trans (card_le_card ?_) few
    intro j hj
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hj).1 dv,b.ne'⟩
  have size : p-1 ≤ v^2 * d.totient := calc
    _ = i*d := eqn
    _ ≤ v * (v*d.totient) := Nat.mul_le_mul small ((count dp).trans (Nat.mul_le_mul_right _ le))
    _ = _ := by ring
  obtain ⟨pr,h⟩ := ok
  obtain ⟨e,_⟩ := abs_le.mp (h d dv)
  have vp : 0 < (v:ℝ) := by exact_mod_cast (by omega : 0<v)
  have ep : 0 < ((p-1:ℕ):ℝ) := by exact_mod_cast b
  have main : (Q.card:ℝ) ≤ (v:ℝ)^2 * (d.totient * ((Q.card:ℝ)/((p-1:ℕ):ℝ))) := by
    rw [←mul_assoc,←mul_div_assoc,le_div_iff₀ ep,mul_comm (Q.card:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
  have err : 4*(v:ℝ)^2*(2*(Q.card:ℝ)/(v:ℝ)^3) ≤ Q.card := by
    field_simp
    nlinarith [show (8:ℝ) ≤ v by exact_mod_cast big]
  have hh := mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 4*(v:ℝ)^2 by positivity)
  norm_cast at hh
  have z : (3:ℝ)*Q.card ≤ 4*(v:ℝ)^2 * #{n ∈ Q | orderOf ((n:ℕ):ZMod p)=d} := by
    push_cast at hh
    linarith
  exact_mod_cast z

#print axioms lower_order

end
end Proofs.Beal.VariableOrbitPairHalf
