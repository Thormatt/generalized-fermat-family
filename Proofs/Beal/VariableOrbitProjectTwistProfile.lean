module

public import Proofs.Beal.VariableOrbitProjectTwistGlobal
public import Proofs.Beal.VariableOrbitProjectLocalTower
import Mathlib.Tactic

/-! # Local signed profiles and the two symmetries of a projected class -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectTwistProfile
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

open VariableCover (Cover rotateClass PowerClasses)
open VariableLocalization (classMap powerMap)
open VariableSplitThirdChain (D D_apply)
open VariableOrbitProjectKernel (Cyclic norm)
open VariableOrbitProjectDescent (Profile)
open VariableOrbitProjectTwistGlobal (character semiconj cyclic square fixed localScale)
open VariableSplitSigned (signedCharacter)

variable {E L : Type*} [Field E] [CharZero E] [Field L] [CharZero L]
    {q : ℕ} [Fact q.Prime] {p n : ℕ} {β : E}
    [IsDedekindDomain (Cover q (β^2))]
    {j φ σ : E →+* E} (scale : 2*β=(p:E)^n)
local notation "J" => ClassGroup (Cover q (β^2))
local notation "F" => classMap q φ (square scale φ)
local notation "S" => classMap q σ (square scale σ)
local notation "j₀" => classMap q j (square scale j)

theorem positive {P : J} (c : Function.Commute φ σ) (fix : S P=P) :
    S (D F (P^2))=D F (P^2) := by
  have h := semiconj (q:=q) (square scale σ) (square scale φ) (square scale φ) c.symm
  rw [D_apply,map_div,h (P^2),map_pow,fix]

theorem negative {P : J} (c : Function.Commute φ j) (neg : j₀ P=P⁻¹) :
    norm j₀ 2 (D F (P^2))=1 := by
  have h := semiconj (q:=q) (square scale j) (square scale φ) (square scale φ) c.symm
  have e : j₀ (D F (P^2)) = (D F (P^2))⁻¹ := by
    rw [D_apply,map_div,h (P^2),map_pow,neg,inv_pow,map_inv,inv_div]
    simp [div_eq_mul_inv,mul_comm]
  simp only [VariableOrbitProjectKernel.step,VariableOrbitProjectKernel.zero,mul_one,e,mul_inv_cancel]

variable [Fact (Odd q)] (ne : β≠0) {r : E} (hr : IsPrimitiveRoot r q)
    {ψ : L →+* L} {f : E →+* L} [IsDedekindDomain (Cover q ((f β)^2))] {a m : ℕ}
local notation "M" => ClassGroup (Cover q ((f β)^2))
local notation "ρ" => rotateClass (d:=β^2) r hr.pow_eq_one
local notation "G" => classMap q ψ (square (localScale scale f) ψ)
local notation "ι" => classMap q f (map_pow f β 2)
local notation "χ₀" => signedCharacter q (β:=β) rfl ne
local notation "χ₁" => signedCharacter q (β:=f β) rfl (Iff.mpr (map_ne_zero f) ne)

theorem projected (c : Cyclic q 2 ρ j₀) (cop : q.Coprime a) (per : ∀ x, φ^[a] x=x)
    (fix : φ r=r) (cm : Function.Commute j φ)
    (compat : Function.Semiconj f φ ψ) (localPer : ∀ x, ψ^[a] x=x) (P : J)
    (lift : ∃ U T : M, U^(q^m:ℕ)=ι P / T ∧ T^2=1 ∧ χ₁ (D G (U^2))≠1) :
    Profile (H:=PowerClasses q E) (K:=PowerClasses q L)
      ρ j₀ χ₀ (D F (P^2)) ((q-1)*m) (powerMap q f) := by
  have hr' := hr.map_of_injective f.injective
  have fix' : ψ (f r)=f r := (compat r).symm.trans (congrArg f fix)
  have nb := (map_ne_zero f).mpr ne
  have cg := cyclic scale ne hr cop per fix
  have cl := cyclic (localScale scale f) nb hr' cop localPer fix'
  have turn : Function.Semiconj ι ρ
      (rotateClass (d:=(f β)^2) (f r) hr'.pow_eq_one) :=
    VariableLocalization.rotate_commutes q f (map_pow f β 2) r hr.pow_eq_one
      (f r) hr'.pow_eq_one rfl
  have ff := semiconj (q:=q) (map_pow f β 2) (square scale φ) (square (localScale scale f) ψ)
    compat
  refine VariableOrbitProjectDescent.profile (H:=PowerClasses q E) (K:=PowerClasses q L)
    (χ:=χ₀) (ω:=χ₁) c cg.comm
    (semiconj (square scale j) (square scale φ) (square scale φ) cm) turn ff cl
    (VariableSplitTorsion.invariant _ hr' rfl nb) (character ne f) (cg.project (P^2)) ?_
  obtain ⟨U,T,hu,two,digit⟩ := lift
  have h : ι (D F (P^2))=D G ((ι P)^2) := by
    rw [D_apply,D_apply,map_div,ff (P^2),map_pow]
  rw [D_apply] at h
  rw [h]
  exact VariableOrbitProjectCover.endpoint ψ (square (localScale scale f) ψ) rfl nb
    (f r) hr' (fixed (localScale scale f) ψ) fix' cop localPer hu two digit

#print axioms positive
#print axioms negative
#print axioms projected

end
end Proofs.Beal.VariableOrbitProjectTwistProfile
