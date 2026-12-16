module

public import Proofs.Beal.VariableOrbitReverseDivisors
import Mathlib.Tactic

/-! # An explicit integer inequality for the main term of the primitive-root count -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseScale
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter
variable {p B : ℕ}

def mult (p : ℕ) := 2^(p-1).primeFactors.card

theorem select (large : 16≤p) :
    ∃ B : ℕ, 0<B ∧ B≤p ∧ p^2≤B^3 ∧ B^3 ≤ 8*p^2 := by
  have ex : ∃ B : ℕ, p^2 ≤ B^3 :=
    ⟨p,Nat.pow_le_pow_right (by omega) (by decide)⟩
  let v := Nat.find ex
  have sc : p^2 ≤ v^3 := Nat.find_spec ex
  have sm : v ≤ p := Nat.find_min' ex (Nat.pow_le_pow_right (by omega) (by decide))
  have ge : 2≤v := by
    by_contra! low
    have e := sc.trans (Nat.pow_le_pow_left (show v≤1 by omega) _)
    have lo := Nat.pow_le_pow_left large 2
    omega
  have prev : (v-1)^3 < p^2 :=
    lt_of_not_ge (Nat.find_min ex (show v-1<v by omega))
  refine ⟨v,by omega,sm,sc,?_⟩
  calc
    _ ≤ (2*(v-1))^3 := Nat.pow_le_pow_left (by omega) _
    _ = 8*(v-1)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ prev.le

theorem main (large : 16≤p) (bound : 1024^3 * (mult p)^6 < p-1) (sc : B^3 ≤ 8*p^2) :
    2*B*mult p*p < (p/8)*(p-1).totient := by
  have h : 64*B*(mult p)^2 < p := by
    apply lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _)
    calc
      _ = 64^3 * B^3 * (mult p)^6 := by ring
      _ ≤ 64^3 * (8*p^2) * (mult p)^6 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sc)
      _ = (128^3*(mult p)^6)*p^2 := by ring
      _ ≤ (1024^3*(mult p)^6)*p^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ < p*p^2 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
      _ = p^3 := by ring
  have tot : p-1 ≤ (p-1).totient * mult p :=
    VariableOrbitReverseDivisors.totient (by omega)
  suffices 2*B*mult p*p * (32*mult p) < p/8*(p-1).totient * (32*mult p) from
    lt_of_mul_lt_mul_right this (Nat.zero_le _)
  calc
    _ = (64*B*(mult p)^2)*p := by ring
    _ < p*p := Nat.mul_lt_mul_of_pos_right h (by omega)
    _ ≤ (16*(p/8))*(2*(p-1)) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (16*(p/8))*(2*((p-1).totient * mult p)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ tot)
    _ = _ := by ring

theorem eventual : ∀ᶠ p : ℕ in atTop, 16≤p ∧ 1024^3 * (mult p)^6 < p-1 := by
  obtain ⟨N,h⟩ := eventually_atTop.1 VariableOrbitReverseDivisors.bound
  filter_upwards [eventually_ge_atTop 16,eventually_gt_atTop N] with p l n
  exact ⟨l,h (p-1) (by omega)⟩

#print axioms select
#print axioms main
#print axioms eventual

end
end Proofs.Beal.VariableOrbitReverseScale
