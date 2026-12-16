module

public import Proofs.Beal.VariableOrbitProjectCover
public import Proofs.Beal.VariableOrbitProjectClasses
public import Proofs.Beal.VariableOrbitProjectSupport
import Mathlib.Tactic

/-! # Class actions and signed weights on a scaled split curve -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectTwistGlobal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover (Cover rotateClass PowerClasses)
open VariableLocalization (classMap powerMap)
open VariableSplitThirdChain (D D_apply)
open VariableSplitSigned (signedCharacter)
open VariableOrbitProjectKernel (Cyclic norm)

variable {E L : Type*} [Field E] [Field L] {p n : ℕ} {β : E}
    (scale : 2*β=(p:E)^n)

include scale in
theorem localScale (f : E →+* L) : 2*f β=(p:L)^n := by
  simpa only [map_mul,map_ofNat,map_pow,map_natCast] using congrArg f scale

include scale in
theorem fixed [CharZero E] (σ : E →+* E) : σ β=β :=
  mul_left_cancel₀ two_ne_zero ((localScale scale σ).trans scale.symm)

include scale in
theorem square [CharZero E] (σ : E →+* E) : σ (β^2)=β^2 := by
  rw [map_pow,fixed scale σ]

variable {q : ℕ} [Fact q.Prime]

theorem semiconj {d : E} {e : L} [IsDedekindDomain (Cover q d)]
    [IsDedekindDomain (Cover q e)] {i : E →+* L} {φ : E →+* E} {ψ : L →+* L}
    (hd : i d=e) (hf : φ d=d) (hg : ψ e=e) (h : Function.Semiconj i φ ψ) :
    Function.Semiconj (classMap q i hd) (classMap q φ hf) (classMap q ψ hg) := by
  intro x
  rw [VariableSplitCoverAction.class_comp,VariableSplitCoverAction.class_comp]
  have eq : i.comp φ=ψ.comp i := RingHom.ext h
  generalize_proofs
  simp only [eq]

variable [CharZero E] [Fact (Odd q)] [IsDedekindDomain (Cover q (β^2))]
    (ne : β≠0)
local notation "J" => ClassGroup (Cover q (β^2))
local notation "χ₀" => signedCharacter q (β:=β) rfl ne

theorem character [CharZero L] (i : E →+* L) [IsDedekindDomain (Cover q ((i β)^2))]
    (x : J) : powerMap q i (χ₀ x) = signedCharacter q (β:=i β) rfl
      ((map_ne_zero i).mpr ne) (classMap q i (map_pow i β 2) x) :=
  (VariableSplitCoverAction.signed_character_map q i (map_pow i β 2) ne
    ((map_ne_zero i).mpr ne) rfl rfl rfl x).symm

theorem action (σ : E →+* E) (x : J) :
    powerMap q σ (χ₀ x) = χ₀ (classMap q σ (square scale σ) x) :=
  (VariableSplitCoverAction.signed_character_map q σ (square scale σ) ne ne
    (fixed scale σ) rfl rfl x).symm

variable {r : E} (hr : IsPrimitiveRoot r q) {j φ σ : E →+* E}
local notation "ρ" => rotateClass (d:=β^2) r hr.pow_eq_one

include ne in
theorem cyclic {a : ℕ} (cop : q.Coprime a) (per : ∀ x, φ^[a] x=x) (fix : φ r=r) :
    Cyclic q a ρ (classMap q φ (square scale φ)) :=
  VariableOrbitProjectCover.cyclic φ (square scale φ) rfl ne r hr (fixed scale φ) fix cop per

theorem weight {g i : ℕ} (c : Cyclic q 2 ρ (classMap q j (square scale j))) (sr : σ r=r^g)
    (cm : Function.Commute σ j) {x : J} (neg : norm (classMap q j (square scale j)) 2 x=1)
    (fix : classMap q σ (square scale σ) ((D ρ)^[i] x)=(D ρ)^[i] x) :
    powerMap q σ (χ₀ x) ^ (g^i:ℕ) = χ₀ x := by
  rw [action scale ne]
  exact VariableOrbitProjectWeight.weight (H:=PowerClasses q E) (χ:=χ₀) c
    (VariableSplitTorsion.invariant r hr rfl ne)
    (VariableSplitTameWeight.action r hr g σ (square scale σ) sr)
    (semiconj (square scale σ) (square scale j) (square scale j) cm) neg fix

#print axioms localScale
#print axioms fixed
#print axioms square
#print axioms semiconj
#print axioms character
#print axioms action
#print axioms cyclic
#print axioms weight

end
end Proofs.Beal.VariableOrbitProjectTwistGlobal
