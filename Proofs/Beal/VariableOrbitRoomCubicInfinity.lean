module

public import Proofs.Beal.VariableOrbitRoomCubicFamily
public import Proofs.Beal.VariableOrbitRoomCubicVisible
public import Proofs.Beal.VariableOrbitRoomFourthJoint
public import Proofs.Beal.VariableOrbitRoomInfinity
import Mathlib.Tactic

/-! # The infinity chart under the third-power class-group bound -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicInfinity
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover
open scoped VariableAmbient
open VariableOrbitRoomFourthJoint (End)
open VariableOrbitRoomCubicOrient (C)
open VariableOrbitRoomCubicModel (good nonzero tame_fixed j_fixed virtuality)
open VariableOrbitRankInfinityPoint (beta)
open VariableOrbitRankNegativePlaces (f)
open VariableOrbitRankInfinityInputs (visible)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
set_option maxHeartbeats 8200000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 320000

theorem exclude : End p q := by
  intro E _ _ _ B _ _ _ _ v hv K _ _ _ _ w hw ord g gen a real limit x y ab depth sn input
  let _ : Fact (Odd q) := ⟨a.odd⟩
  obtain ⟨j,hj⟩ := a.odd
  have hg : 2*j+1=q := hj.symm
  have pos : 2<q := by have := a.large;omega
  obtain ⟨l,base⟩ := a.base
  obtain ⟨M,_,_,_,i,solves⟩ := VariableSplitSamples.finite_extension q K
  let β := VariableAwayAssembly.embed E a.h hv (beta j (C v))
  have model : β=VariableAwayAssembly.embed E a.h hv (beta j (C v)) := rfl
  have ns := (VariableOrbitRoomCubicDegree.good hw a.big a.degree a.size).2.2
  have nt := good E a.h hv hw a.big ns
  have ne := nonzero E a.h hv model a.big nt
  let _ : IsDedekindDomain (Cover q (β^2)) := cover_dedekind q (pow_ne_zero _ ne)
  let _ : ∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E a.h hw i t β)^2)) :=
    fun t => cover_dedekind q (pow_ne_zero _ ((map_ne_zero (f E a.h hw i t)).mpr ne))
  have hj' := j_fixed E a.h hv model a.big
  have hs := tame_fixed E a.h hv model gen
  have bright := VariableOrbitRoomCubicVisible.places E a.h hv hw model hg a.big a.degree a.size a.cop real
  have seen := visible E a.h hw i ne bright
  choose X D A hu shift using bright
  obtain ⟨t,off⟩ := VariableOrbitRankInfinityOffset.offset a.h hw
  obtain ⟨m,n,hm,div,nd,nn⟩ := VariableOrbitRankDepth.extract K pos ab depth sn
  have family := VariableOrbitRoomCubicFamily.family E a.h hv hw i gen ne hj' hs t X D A
    hu off a.degree a.size model a.big a.large div nd hg (by omega) hm solves input (shift t)
  exact VariableOrbitRoomCubicNegative.exclude E a.h hv hw ord i gen limit ne hj' hs
    (VariableOrbitClassInput.of_inverse hv (by have := a.big;omega) a.odd base)
    (virtuality E a.h hv model hg a.big nt ne) seen
    a.big a.large a.degree a.size (VariableOrbitRoomCubicFamily.nonzero a.large ns nd nn) family

#print axioms exclude

end
end Proofs.Beal.VariableOrbitRoomCubicInfinity
