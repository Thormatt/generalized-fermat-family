module

public import Proofs.Beal.VariableOrbitRankMinus
public import Proofs.Beal.VariableRelativeClasses
import Mathlib.Tactic

/-! # The q-part of the index of extension

For an extension of relative degree prime to q the extension kernel
has order prime to q. Consequently every q-power dividing the index
divides the reduced numerator of the relative class number.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankIndex
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

open NumberField VariableClassAction
open VariableRelativeClasses (numerator)

variable (C B : Type*) [Field C] [Field B] [NumberField C] [NumberField B]
    [Algebra C B]
local notation "f" => ClassGroup.extendedHom (𝓞 C) (𝓞 B)

theorem index : (f).range.index ∣ numerator C B * Nat.card (f).ker := by
  have nc : classNumber C = Nat.card (f).ker * Nat.card (f).range := by
    rw [Subgroup.card_ker_mul_card_range,Nat.card_eq_fintype_card]
    rfl
  have nb : classNumber B = Nat.card (f).range * (f).range.index := by
    rw [Subgroup.card_mul_index,Nat.card_eq_fintype_card]
    rfl
  have eq : classNumber B * Nat.card (f).ker = classNumber C * (f).range.index := by
    rw [nb,nc]
    ac_rfl
  apply Nat.dvd_of_mul_dvd_mul_left
    (Nat.gcd_pos_of_pos_left (classNumber C) (classNumber_pos B))
  rw [numerator,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),eq]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) dvd_rfl

variable {q : ℕ} [hq : Fact q.Prime] (degree : q.Coprime (Module.finrank C B))

include degree in
theorem kernel : q.Coprime (Nat.card (f).ker) := by
  apply hq.out.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' q hd
  have eq : x^q = 1 := hx ▸ pow_orderOf_eq_one x
  have one : x = 1 := Subtype.ext (VariableTransfer.trivial_of_extension degree
    (show (x.val)^q=1 from congrArg Subtype.val eq) x.property)
  rw [one,orderOf_one] at hx
  exact hq.out.ne_one hx.symm

include degree in
theorem prime_power {n : ℕ} (dvd : q^n ∣ (f).range.index) : q^n ∣ numerator C B :=
  ((kernel C B degree).pow_left n).dvd_of_dvd_mul_right (dvd.trans (index C B))

include degree in
theorem dvd (σ : B ≃+* B) (fix : ∀ x, σ (algebraMap C B x) = algebraMap C B x)
    (odd : Odd q) : Nat.card {x : ClassGroup (𝓞 B) // x^q=1 ∧ action B σ x=x⁻¹} ∣
      numerator C B := by
  have d := VariableOrbitRankMinus.dvd σ C fix odd
  obtain ⟨n,hn⟩ := VariableOrbitRankMinus.prime_power (q:=q) σ
  rw [hn] at d ⊢
  exact prime_power C B degree d

#print axioms index
#print axioms kernel
#print axioms prime_power
#print axioms dvd

end
end Proofs.Beal.VariableOrbitRankIndex
