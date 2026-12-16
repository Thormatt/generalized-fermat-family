module

public import Proofs.Beal.VariableOrbitRoomKernel
public import Proofs.Beal.VariableOrbitRoomChange
import Mathlib.Tactic

/-! # Two local witnesses can be checked in a single minimal residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomOnce
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableOrbitRankRadical (localMap)
open VariableOrbitRoomKernel (baseMap kernel)
open VariableOrbitRoomImages (space Images)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
    {K L M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K]
    [Field L] [Finite L] [CharP L q] [Algebra (ZMod q) L]
    [Field M] [Finite M] [CharP M q] {w : K} (hw : IsPrimitiveRoot w p)
    {z : L} (hz : IsPrimitiveRoot z p)
    (ord : orderOf (q:ZMod p)=Module.finrank (ZMod q) K)
    (odd : Odd q)

def Once : Prop :=
  ∃ a b : PowerClasses q E, a ∈ space E h ∧ b ∈ space E h ∧
    Function.Injective (fun u : Fin q × Fin q =>
      baseMap E h hw (a^u.1.val * b^u.2.val))

include odd in
theorem change_field (same : Module.finrank (ZMod q) K = Module.finrank (ZMod q) L)
    (i : L →+* M) {c : PowerClasses q E} (m : c ∈ space E h) :
    localMap E h hz i c=1 ↔ baseMap E h hw c=1 := by
  rw [kernel E h hz i odd m]
  constructor
  · exact fun e => funext (VariableOrbitRoomChange.transport E h hz hw same.symm (fun d => congrFun e d))
  exact fun e => funext (VariableOrbitRoomChange.transport E h hw hz same (fun d => congrFun e d))

include odd ord

theorem images : Once E h hw ↔ Images E h := by
  constructor
  · rintro ⟨a,b,ha,hb,inj⟩
    refine ⟨a,b,ha,hb,?_⟩
    intro L M _ _ _ _ _ _ _ z hz deg i u v eq
    let f (x : Fin q × Fin q) := a^x.1.val * b^x.2.val
    have ok (x : Fin q × Fin q) : f x ∈ space E h :=
      (space E h).mul_mem ((space E h).pow_mem ha _) ((space E h).pow_mem hb _)
    have test := change_field E h hw hz odd (ord.symm.trans deg) i
      ((space E h).div_mem (ok u) (ok v))
    have zero : localMap E h hz i (f u / f v) = 1 := by
      rw [map_div]
      exact div_eq_one.mpr eq
    apply inj
    have z := test.mp zero
    rw [map_div] at z
    exact div_eq_one.mp z
  rintro ⟨a,b,ha,hb,inj⟩
  refine ⟨a,b,ha,hb,?_⟩
  intro u v eq
  apply inj hw ord (RingHom.id K)
  funext d
  dsimp only
  rw [VariableOrbitRoomKernel.component,VariableOrbitRoomKernel.component]
  exact congrArg (powerMap q (VariableOrbitWittInclude.ext q (RingHom.id K))) (congrFun eq d)

#print axioms change_field
#print axioms images

end
end Proofs.Beal.VariableOrbitRoomOnce
