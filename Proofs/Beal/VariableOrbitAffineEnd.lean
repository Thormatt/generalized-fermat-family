module

public import Proofs.Beal.VariableOrbitBadDivision
import Mathlib.Tactic

/-! # Local character lines and their translates at the endpoint

The local root A controls a translate of the last torsion line. The
translate depends on the parity of the root depth. Interior classes
lie on the unshifted line. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitAffineEnd
open VariableCover VariableLocalization VariableSplitThirdChain VariableSplitStable
open VariableOrbitBadDivision VariableSplitTameDouble
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {C : Type*} [CommGroup C]

def On (t x : C) : Prop := ∃ a : ℤ, x=t^a

def AtEnd (m : ℕ) (t a x : C) : Prop := On t (x / a^((-1:ℤ)^m))

theorem only_one {m : ℕ} {t a : C} (h : AtEnd m t a 1) : On t a := by
  obtain ⟨z,e⟩ := h
  refine ⟨z * (-((-1:ℤ)^m)),?_⟩
  rw [zpow_mul,←e,one_div,zpow_neg,inv_zpow,inv_inv,←zpow_mul,←sq,pow_right_comm]
  simp

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
    {K : Type*} [Field K] [CharZero K] {e b : K} [IsDedekindDomain (Cover q e)]
    (r : K) (hr : IsPrimitiveRoot r q) (hb : b^2=e) (ne : b≠0)
    {k : ℕ} (W : ClassGroup (Cover q e))
    (lift : (D (rotateClass (d:=e) r hr.pow_eq_one))^[k] W=generator q b hb)
    (nz : VariableSplitSigned.signedCharacter q hb ne W≠1)

local notation "G" => ClassGroup (Cover q e)
local notation "λ₀" => D (rotateClass (d:=e) r hr.pow_eq_one)
local notation "χ" => VariableSplitSigned.signedCharacter q hb ne

include lift nz

theorem before (P A : G) {n m : ℕ} (lt : n < (q-1)*m) (root : λ₀^[n] P=A^(q^m:ℕ)) :
    On (χ W) (χ P) := by
  obtain ⟨X,hx,_⟩ := correction r hr hb ne P A lt.le root
  exact (top r hr hb ne W lift nz).interior (by omega) hx

theorem endpoint (P A : G) {m : ℕ} (root : λ₀^[(q-1)*m] P=A^(q^m:ℕ)) :
    AtEnd m (χ W) (χ A) (χ P) := by
  obtain ⟨X,hx,hχ⟩ := correction r hr hb ne P A le_rfl root
  rw [Nat.sub_self,Function.iterate_zero_apply] at hx
  obtain ⟨a,ha⟩ := (top r hr hb ne W lift nz).value hx
  exact ⟨a,by rw [←ha,map_div,hχ]⟩

#print axioms only_one
#print axioms before
#print axioms endpoint

end
end Proofs.Beal.VariableOrbitAffineEnd
