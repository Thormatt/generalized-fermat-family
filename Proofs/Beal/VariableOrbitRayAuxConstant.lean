module

public import Proofs.Beal.VariableOrbitRayAuxKernel
import Mathlib.Tactic

/-! # Projective collapse in the presence of erased places -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxConstant
open Finset NumberField VariableUnits VariableRealFactor
open VariableOrbitRayUnitEquation (index Common)
noncomputable section
set_option maxHeartbeats 800000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p

open VariableOrbitRayUnitDual (Dual)
open VariableOrbitRayUnitFold (vector)
open VariableFoldedMatrix (DigitData)
open VariableOrbitRayAuxPolynomial
variable {α : Type*} {m n : ℕ}
    {v w L : ZMod p → ZMod q} {c : ZMod q} {e : Word p q}
    {g : ZMod p} {R : Fin m → ZMod q} {A : Fin n → ZMod q}
    {ok : α → ZMod p → Prop} {f : α → ZMod p → ZMod q}

/-- Test only complete windows. Every survivor must be constant and
defined at all labels. -/
def Clear (g : P) (R : Fin m → Q) (ok : α → P → Prop) (f : α → P → Q) : Prop :=
  ∀ x : α, (∀ a : P, a ≠ 0 → (∀ i : Fin m, ok x (a*g^i.val)) →
      eval g R (f x) a = 0) →
    ∃ y : Q, ∀ a : P, a ≠ 0 → ok x a ∧ f x a = y

def Compatible (w : P → Q) (e : Word p q) (ok : α → P → Prop)
    (f : α → P → Q) : Prop :=
  ∃ (x : α) (c : Q), ∀ a : P, a ≠ 0 → ok x a → f x a = W w e a + c

theorem constant (rec : Recurrence v w g R A) (clear : Clear g R ok f)
    (first : Common v e) (second : Compatible w e ok f) : Common w e := by
  obtain ⟨x,k,hk⟩ := second
  have pass (a : P) (ha : a ≠ 0) (valid : ∀ i : Fin m, ok x (a*g^i.val)) :
      eval g R (f x) a = 0 :=
    window rec first a ha (f x) k fun i =>
      hk _ (mul_ne_zero ha (pow_ne_zero _ rec.nonzero)) (valid i)
  obtain ⟨y,hy⟩ := clear x pass
  refine ⟨y-k,fun a ha => ?_⟩
  obtain ⟨valid,eq⟩ := hy a ha
  exact eq_sub_iff_add_eq.mpr ((hk a ha valid).symm.trans eq)

theorem eliminate (dual : Dual (v+w) L c) (rec : Recurrence v w g R A)
    (clear : Clear g R ok f) (first : Common v e) (second : Compatible w e ok f) :
    e = 0 :=
  VariableOrbitRayAuxKernel.recover dual first (constant rec clear first second)

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
    (ne : q ≠ p) (hl : 2 < q) (d : DigitData p q)

include hz ne hl

/-- Only require auxiliary data for actual quadratic factorizations. -/
theorem test (dual : Dual (vector d + w) L c) (rec : Recurrence (vector d) w g R A)
    (clear : Clear g R ok f)
    (lift : ∀ (e : Word p q) (y : O K) {a b : ℤ}, IsCoprime a b →
      ∀ {H : O K}, H = 1 ∨ H = delta hz → ∀ n : ℕ,
      (p:O K)^n * quadratic hz a b = H * ((unitWord hz e:O K)*y^q) →
      Compatible w e ok f)
    (e : Word p q) (y : O K) (r : ℤ) (hr : ¬ (q:ℤ) ∣ r)
    (hd : (q:O K)^2 ∣ (unitWord hz e:O K)*y^q - (r:O K))
    {a b : ℤ} (hab : IsCoprime a b) {H : O K} (hH : H = 1 ∨ H = delta hz)
    (n : ℕ) (eq : (p:O K)^n * quadratic hz a b = H * ((unitWord hz e:O K)*y^q)) :
    e = 0 :=
  eliminate dual rec clear (VariableOrbitRayAuxKernel.congruence hz ne hl d e y r hr hd)
    (lift e y hab hH n eq)

#print axioms constant
#print axioms eliminate
#print axioms test

end
end Proofs.Beal.VariableOrbitRayAuxConstant
