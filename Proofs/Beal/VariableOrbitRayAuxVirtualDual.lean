module

public import Proofs.Beal.VariableOrbitRayAuxRepresentatives
import Mathlib.Tactic

/-! # Recover virtual classes from split logarithms modulo constants -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxVirtualDual
open Finset NumberField VariableUnits VariableRealFactor
noncomputable section
set_option maxHeartbeats 800000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p
open VariableOrbitRayAuxResidue (point Y)
open VariableOrbitRayAuxSymbol (Log)
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
local notation "M" => ZMod ℓ
variable {d : ZMod p → ZMod ℓ} {lg : ZMod ℓ → ZMod q}
    {family : (ZMod p → ZMod q) → Prop}

open VariableOrbitRayAuxLocal (Constant Realizes)
open VariableOrbitRayAuxVirtual (Colors Detect)
open VariableOrbitRayAuxDirect (Virtual Test)
open VariableOrbitRayAuxRepresentatives (Rep Tables values realizes recover)
variable {K : Type*} [Field K] [NumberField K]
    {I : Type*} [Fintype I] {T : I → O K} {R : I → ZMod p → ZMod q}
    {u : O K} {e : I → ZMod q}

/-- A dual column for each representative vanishes at label zero,
kills constants and all other columns, and detects this column. -/
def Dual (R : I → P → Q) : Prop :=
  ∀ i : I, ∃ L : P → Q, L 0 = 0 ∧ (∑ a, L a) = 0 ∧
    (∑ a, L a * R i a) ≠ 0 ∧ ∀ j, j ≠ i → (∑ a, L a * R j a) = 0

def Independent (R : I → P → Q) : Prop :=
  ∀ e : I → Q, Constant (values R e) → e = 0

theorem independent (dual : Dual R) : Independent R := by
  intro e constant
  obtain ⟨c,hc⟩ := constant
  funext i
  obtain ⟨L,zero,total,here,others⟩ := dual i
  have vanish : ∑ a, L a * values R e a = 0 := by
    calc
      _ = ∑ a, L a * c := by
        apply sum_congr rfl
        intro a _
        by_cases h : a = 0
        · simp [h,zero]
        rw [hc a h]
      _ = 0 := by rw [←sum_mul,total,zero_mul]
  have diag : ∑ a, L a * values R e a = -(e i * ∑ a, L a * R i a) := by
    simp only [values,mul_neg,sum_neg_distrib,mul_sum]
    rw [sum_comm]
    congr 1
    rw [sum_eq_single i]
    · exact sum_congr rfl fun a _ => mul_left_comm _ _ _
    · intro j _ nej
      simp_rw [mul_left_comm (L _) (e j)]
      rw [←mul_sum,others j nej,mul_zero]
    · simp
  rw [diag,neg_eq_zero,mul_eq_zero] at vanish
  exact vanish.resolve_right here

/-- This assumption is only about inverse representatives in the
multiplicative group of the real field modulo qth powers. -/
def Spans (q : ℕ) (T : I → O K) : Prop :=
  ∀ u : O K, u ≠ 0 → Virtual q u → ∀ r : ℤ, ¬ (q:ℤ) ∣ r →
    (q:O K)^2 ∣ u-(r:O K) → ∃ e : I → ZMod q, Rep T u e

variable {z : K} (hz : IsPrimitiveRoot z p)
include hz

theorem detect (log : Log lg) (tables : Tables hz d lg T R) (span : Spans q T)
    (ind : Independent R) (in_family : ∀ e : I → Q, family (values R e)) :
    Detect hz d lg family := by
  intro u nu hv r hr congr
  obtain ⟨e,rep⟩ := span u nu hv r hr congr
  exact ⟨values R e,in_family e,realizes hz log tables rep,
    fun hc => recover rep (ind e hc)⟩

theorem test (log : Log lg) (np : (p:M) ≠ 0) (nd : ∀ i, i ≠ 0 → d i ≠ 0)
    (tables : Tables hz d lg T R) (span : Spans q T) (dual : Dual R)
    (sieve : VariableOrbitRayAuxLocal.Sieve d lg (fun f => ∃ e, values R e = f)) :
    Test hz q :=
  VariableOrbitRayAuxVirtual.test hz log np nd sieve
    (detect hz log tables span (independent dual) fun e => ⟨e,rfl⟩)

theorem labeled {α : Type*} {label : P → α}
    (log : Log lg) (np : (p:M) ≠ 0) (nd : ∀ i, i ≠ 0 → d i ≠ 0)
    (tables : Tables hz d lg T R) (span : Spans q T) (ind : Independent R)
    (rows : ∀ i, Colors label (R i))
    (clear : VariableOrbitRayAuxVirtual.Partition d lg label) : Test hz q := by
  refine VariableOrbitRayAuxVirtual.labeled hz log np nd clear
    (detect hz log tables span ind ?_)
  intro e a ha b hb same
  exact congrArg Neg.neg (sum_congr rfl fun i _ =>
    congrArg (e i * ·) (rows i a ha b hb same))

#print axioms independent
#print axioms detect
#print axioms test
#print axioms labeled

end
end Proofs.Beal.VariableOrbitRayAuxVirtualDual
