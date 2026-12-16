module

public import Proofs.Beal.VariableOrbitPairIndexClass
public import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-! # A reduced progression excluding small factors from the odd half of p minus one -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBTProgression
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500


open VariableOrbitPairIndexClass (Fits compatible)
open VariableOrbitPlaneBox (primes)

def M (L : ℕ) := 4 * L.factorial
def s (L : ℕ) := M L - 1

theorem four (L : ℕ) : 4 ≤ M L := by
  unfold M
  have := Nat.factorial_pos L
  omega

instance (L : ℕ) : NeZero (M L) := ⟨by have := four L; omega⟩

theorem cop (L : ℕ) : (s L).Coprime (M L) := by
  exact (Nat.coprime_self_sub_left (NeZero.pos (M L))).mpr (Nat.coprime_one_left _)

theorem fits (L : ℕ) : Fits 2 (M L) (s L) := by
  apply compatible (by decide) (show 2*2 ∣ M L from dvd_mul_right 4 _)
  change (4 * L.factorial - 1) % 4 = 3%4
  have := Nat.factorial_pos L
  omega

theorem avoid {L X p : ℕ} (mem : p ∈ primes (M L) (s L) X) :
    ∃ d : ℕ, p-1 = 2*d ∧ Odd d ∧ ∀ r ∈ d.primeFactors, L<r := by
  obtain ⟨pr,_,res⟩ := VariableOrbitPlaneBox.mem.mp mem
  obtain ⟨d,e,od⟩ := fits L p pr res
  refine ⟨d,e,od,?_⟩
  intro r hr
  by_contra! low
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hr
  have a : r ∣ M L := dvd_mul_of_dvd_right (prime.dvd_factorial.mpr low) _
  have plus : p+1 ≡ M L [MOD r] := by
    have one : s L + 1 = M L := Nat.sub_add_cancel (NeZero.pos (M L))
    exact one ▸ (res.of_dvd a).add_right 1
  have b : r ∣ p+1 := (Nat.modEq_zero_iff_dvd).mp
    (plus.trans (Nat.modEq_zero_iff_dvd.mpr a))
  have c : r ∣ p-1 := by rw [e]; exact dvd_mul_of_dvd_right dvd _
  have two := Nat.dvd_sub b c
  rw [show p+1-(p-1)=2 by have := pr.two_le; omega] at two
  have id := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp two
  rw [id] at dvd
  exact od.not_two_dvd_nat dvd

theorem coprime {L r : ℕ} (lo : 2≤L) (pr : r.Prime) (gt : L<r) : (M L).Coprime r := by
  apply Nat.Coprime.symm
  apply pr.coprime_iff_not_dvd.mpr
  intro e
  rcases pr.dvd_mul.mp e with two|small
  · have d : r ∣ 2 := pr.dvd_of_dvd_pow (show r ∣ 2^2 from two)
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega
  exact gt.not_ge (pr.dvd_factorial.mp small)


#print axioms cop
#print axioms fits
#print axioms avoid
#print axioms coprime

end
end Proofs.Beal.VariableOrbitBTProgression
