module

public import Proofs.Beal.VariableOrbitOddDeepExplicit
import Mathlib.Tactic

/-! # Checking the progression at five and the Wieferich obstruction at 1093 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepControls
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1200

open VariableOrbitOddDeepProgression (On Offsets)
open VariableOrbitOddDeepScalar (residue modulus)
open VariableOrbitOddDeepDivisor (M)
open VariableOrbitOddDeepExplicit (fixed nonzero effect)
open VariableOrbitRayShiftScalar (fermat)
local instance q5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance q1093 : Fact (Nat.Prime 1093) := ⟨by norm_num⟩

theorem numbers : M 5=3978 ∧ residue 5 (M 5) 1=79559 ∧ modulus 5 (M 5)=1591200 := by
  decide

theorem offsets_five : Offsets 5 1 := by
  apply fixed (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [numbers.2.1]
  decide

theorem five :
    Set.Infinite {p : ℕ | p.Prime ∧ p ≡ 79559 [MOD 1591200]} ∧
    ∀ p : ℕ, p.Prime → p ≡ 79559 [MOD 1591200] → 5<p ∧
      ∀ a b c : ℤ, Int.gcd (Int.gcd a b) c=1 → a^p+b^p=c^5 → (5:ℤ)∣a*b*c := by
  obtain ⟨many,all⟩ := effect (by decide) (by decide) offsets_five
  simp only [On,numbers.2.1,numbers.2.2] at many all
  exact ⟨many,fun p pr r => ⟨(all p pr r).1,fun _ _ _ => (all p pr r).2⟩⟩

theorem wieferich :
    Nat.Prime 1093 ∧ (2:ZMod (1093^2))^(1093-1)=1 ∧
    ¬∃ c, VariableOrbitOddDeepFamily.Line 1093 c := by
  refine ⟨q1093.out,?_,?_⟩
  · rw [←show ((2:ℕ):ZMod (1093^2))=2 from Nat.cast_two,←Nat.cast_pow,
      ←Nat.cast_one (R:=ZMod (1093^2)),ZMod.natCast_eq_natCast_iff]
    decide
  intro h
  have n := ((VariableOrbitOddDeepFamily.audit.2 1093 (by decide)).1).mpr h
  apply n
  rw [fermat,ZMod.natCast_eq_zero_iff]
  decide

#print axioms five
#print axioms wieferich

end
end Proofs.Beal.VariableOrbitOddDeepControls
