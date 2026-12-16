module

public import Proofs.Beal.VariableOrbitShiftVirtual
public import Proofs.Beal.VariableUnramified
public import Proofs.Beal.VariableTransfer
import Mathlib.Tactic

/-! # Descent of a trivial composite power class to the real integers

The two field degrees q−1 and 2 are prime to q. After two norm
descents, integrality of the q-th power implies integrality of the root.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftDescend
open NumberField VariableRealFactor VariableOrbitShiftVirtual
open VariableCusp (descend_power)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400

variable {p q : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
    {B E : Type*} [Field B] [Field E] [NumberField B] [NumberField E]
    [IsCMField B] [IsCyclotomicExtension {p} ℚ B] [IsCyclotomicExtension {p*q} ℚ E]
    (f : B →+* E) {u : O B} (nu : u ≠ 0)

theorem descend (h : VariableAwayFields.Range p q) (odd : Odd q)
    (eq : cl q f nu = 1) : ∃ y : O B, u = y^q := by
  let _ : Algebra B E := f.toAlgebra
  have cop := VariableTransfer.degree_coprime (C:=B) (E:=E) h.ne.symm
  obtain ⟨x,hx⟩ := (VariableDetection.trivial_iff q (image f nu)).mp eq
  change algebraMap B E (algebraMap (O B) B u) = x^q at hx
  obtain ⟨w,hw⟩ := descend_power hq.out.pos cop.symm hx
  have two : (Module.finrank (F B) B).Coprime q := by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two]
    exact odd.coprime_two_left
  change algebraMap (F B) B (u:F B) = w^q at hw
  obtain ⟨y,hy⟩ := descend_power hq.out.pos two hw
  have int : IsIntegral ℤ y := IsIntegral.of_pow hq.out.pos (hy ▸ u.isIntegral_coe)
  let z : O B := ⟨y,int⟩
  exact ⟨z,RingOfIntegers.coe_injective (K:=F B)
    (hy.trans (map_pow (algebraMap (O B) (F B)) z q).symm)⟩

#print axioms descend
end
end Proofs.Beal.VariableOrbitShiftDescend
