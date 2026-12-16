module

public import Proofs.Beal.VariableOrbitTwinShift
public import Proofs.Beal.VariableOrbitRayShiftLocal
import Mathlib.Tactic

/-! # A finite test at all split places for the two translated factors

The split Witt digit uses modular exponentiation modulo q². We evaluate
at each nontrivial p-th root in the prime field. No full-order hypothesis
or choice of a single representative place is used.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinBright
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8500

open NumberField VariableAmbient VariableWitt
open VariableOrbitTwinPoles (C)
open VariableOrbitTwinCross (map_C)
open VariableOrbitTwinShift (digit local_test)
open VariableOrbitRankInfinityVisible (Bright)
open VariableOrbitRankInfinityPoint (beta)
open VariableOrbitRankInfinitySign (map_beta)
open VariableOrbitRayShiftLocal (basic basic_eq)
open VariableOrbitRaySlopeMod (binary binary_spec)
open VariableOrbitRayOrbitSum (phase primitive)
open VariableOrbitRayTraceBranch (small)
open VariableAwayAssembly (embed f f_embed)

def value (q : ℕ) [Fact q.Prime] (w : ZMod q) : ZMod q :=
  let d := basic q (binary q)
  2*d (w^2) + d (w^3) - d w - 2*d (w^4)

def Test (p : ℕ) {q : ℕ} [Fact p.Prime] [Fact q.Prime] (w : ZMod q) : Prop :=
  ∀ t : (ZMod p)ˣ, value q (w^(t:ZMod p).val) ≠ 0

def check (p : ℕ) {q : ℕ} [Fact q.Prime] (w : ZMod q) : Bool :=
  (List.range p).all fun j => decide (j=0 ∨ value q (w^j) ≠ 0)

variable {p q g : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {w : ZMod q}

theorem check_iff : check p w = true ↔ Test p w := by
  rw [check,List.all_eq_true]
  simp only [List.mem_range,decide_eq_true_eq]
  constructor
  · intro h t
    exact (h _ (t:ZMod p).val_lt).resolve_left (fun he => t.ne_zero ((ZMod.val_eq_zero _).mp he))
  · intro test j lt
    by_cases h : j = 0
    · exact Or.inl h
    have nz : (j:ZMod p) ≠ 0 := by
      intro e
      exact h ((ZMod.val_natCast_of_lt lt).symm.trans ((ZMod.val_eq_zero _).mpr e))
    right
    simpa only [Units.val_mk0,ZMod.val_natCast_of_lt lt] using test (Units.mk0 _ nz)

theorem formula (x : ZMod q) : digit q x = value q x := by
  simp only [digit,value,basic_eq (binary_spec q)]

theorem fixed (x : ZMod q) : (Z q x)^q = Z q x := by
  rw [Z,←map_pow,←liftRoot_pow,ZMod.pow_card]

variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    (hw : IsPrimitiveRoot w p) {β : E} (model : β = embed E h hv (beta g (C v)))
include model

theorem image : f E h hw β = beta g (C (Z q w)) := by
  rw [model,map_beta,map_C,map_beta,map_C,f_embed,fixed]

theorem criterion (hg : 2*g+1=q) (big : 7 ≤ p) :
    Test p w ↔ ∀ t : (ZMod p)ˣ, Bright q (small E h hw t β) := by
  unfold Test
  apply forall_congr'
  intro t
  change value q (phase w (t:ZMod p)) ≠ 0 ↔ _
  rw [small,image E h hv _ model,←formula,local_test (primitive hw t.ne_zero) hg big]

theorem places (hg : 2*g+1=q) (big : 7 ≤ p) (test : Test p w) :
    ∀ t : (ZMod p)ˣ, Bright q (small E h hw t β) :=
  (criterion E h hv hw model hg big).mp test

#print axioms check_iff
#print axioms formula
#print axioms image
#print axioms criterion
#print axioms places

end
end Proofs.Beal.VariableOrbitTwinBright
