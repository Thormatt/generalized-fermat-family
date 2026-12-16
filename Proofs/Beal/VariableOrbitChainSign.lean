module

public import Proofs.Beal.VariableOrbitPrimeSigns
import Mathlib.Tactic

/-! # Prescribing a nonsquare while keeping three linear forms coprime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitChainSign
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {ℓ : ℕ} [hl : Fact ℓ.Prime]
local notation "K" => ZMod ℓ

def Avoid {l : ℕ} (x : ZMod l) : Prop := x≠0 ∧ x≠ -1 ∧ x≠ -3

theorem one (big : 3<ℓ) : Avoid (1:K) := by
  have n : (4:K) ≠ 0 := by
    rw [←Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by
      have := hl.out.odd_of_ne_two (by omega)
      obtain ⟨k,h⟩ := this;omega)
  exact ⟨one_ne_zero,fun e => n (by linear_combination 2*e),
    fun e => n (by linear_combination e)⟩

private theorem eleven_choice :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    ∃ x : ZMod 11, Avoid x ∧ quadraticChar (ZMod 11) x= -1 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact ⟨2,by unfold Avoid; decide,by rw [quadraticChar_neg_one_iff_not_isSquare];decide⟩

theorem choose (big : 3<ℓ) : ∃ x : K, Avoid x ∧ quadraticChar K x= -1 := by
  by_cases eleven : ℓ=11
  · subst ℓ
    exact eleven_choice
  have n2 : (2:K) ≠ 0 := by
    rw [←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have n3 : (3:K) ≠ 0 := by
    rw [←Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) big
  have n11 : (11:K) ≠ 0 := by
    rw [←Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
    exact fun d => eleven ((Nat.prime_dvd_prime_iff_eq hl.out (by decide)).mp d)
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one (F:=K)
    (by rw [ringChar.eq K ℓ];omega)
  have nz : a≠0 := fun e => by rw [e,quadraticChar_zero] at ha;omega
  by_cases b : a≠ -1 ∧ a≠ -3
  · exact ⟨a,⟨nz,b⟩,ha⟩
  refine ⟨a*2^2,⟨mul_ne_zero nz (pow_ne_zero _ n2),?_,?_⟩,?_⟩
  · intro e
    push Not at b
    by_cases u : a= -1
    · exact n3 (by linear_combination 4*u-e)
    exact n11 (by linear_combination 4*(b u)-e)
  · intro e
    push Not at b
    by_cases u : a= -1
    · exact one_ne_zero (α:=K) (by linear_combination 4*u-e)
    exact pow_ne_zero 2 n3 (by linear_combination 4*(b u)-e)
  rw [map_mul,ha,quadraticChar_sq_one' n2,mul_one]

#print axioms one
#print axioms choose

end
end Proofs.Beal.VariableOrbitChainSign
