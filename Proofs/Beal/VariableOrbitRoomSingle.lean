module

public import Proofs.Beal.VariableOrbitRoomOnce
public import Proofs.Beal.VariableOrbitRoomSpace
public import Proofs.Beal.VariableOrbitRoomFrob
public import Proofs.Beal.VariableOrbitRoomMove
public import Proofs.Beal.VariableOrbitRoomCycle
import Mathlib.Tactic

/-! # One moved local component supplies both independent images -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSingle
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableAmbient
open VariableOrbitRoomImages (space)
open VariableOrbitRoomKernel (baseMap)
open VariableOrbitRoomOnce (Once)
open VariableOrbitRoomFrob (lift)
open VariableOrbitProjectEmbeddings (action ψ)
open VariableOrbitRankArithmetic (Preliminary)
set_option maxHeartbeats 2800000
set_option maxRecDepth 8500

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (a : Preliminary p q)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K]
    {w : K} (hw : IsPrimitiveRoot w p)

def Moved : Prop :=
  ∃ c ∈ space E a.h, ∃ d : (ZMod p)ˣ,
    lift q K (baseMap E a.h hw c d) ≠ baseMap E a.h hw c d

theorem once (gcd : Nat.gcd (p-1) (q-1)=2)
    (ord : orderOf (q:ZMod p)=Module.finrank (ZMod q) K)
    (moved : Moved E a hw) : Once E a.h hw := by
  obtain ⟨c,mem,d,move⟩ := moved
  obtain ⟨pos,co⟩ := VariableOrbitRoomCycle.cycle a gcd
  rw [ord] at pos co
  let x := baseMap E a.h hw c d
  have inj := VariableOrbitRoomMove.injective (G:=PowerClasses q (T q K))
    (q:=q) (d:=Module.finrank (ZMod q) K) (x:=x) (VariableOrbitRoomFrob.lift q K)
    (VariableKernel.classes_exponent x) pos co (VariableOrbitRoomFrob.cycle (q:=q) (K:=K) x) move
  refine ⟨c,powerMap q (ψ E a.h) c,mem,VariableOrbitRoomSpace.mem E a.h (action E a.h) mem,?_⟩
  intro u v e
  apply inj
  have eq := congrFun e d
  simp only [map_mul,map_pow,Pi.mul_apply,Pi.pow_apply,VariableOrbitRoomFrob.component] at eq
  exact eq

#print axioms once

end
end Proofs.Beal.VariableOrbitRoomSingle
