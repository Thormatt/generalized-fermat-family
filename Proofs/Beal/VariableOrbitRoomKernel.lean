module

public import Proofs.Beal.VariableOrbitRoomDescent
public import Proofs.Beal.VariableOrbitRoomTame
public import Proofs.Beal.VariableOrbitRoomImages
public import Proofs.Beal.VariableOrbitRayTraceFixed
import Mathlib.Tactic

/-! # The fixed part has no new local kernel over unramified residue extensions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomKernel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableOrbitRankInvolutions (τ)
open VariableOrbitRankRadical (localMap)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitWittInclude (ext)
open VariableOrbitRoomTame (invRoot natural)
open VariableOrbitRoomImages (space)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K]
    [Field M] [Finite M] [CharP M q] {w : K} (hw : IsPrimitiveRoot w p)
    (i : K →+* M)

def baseMap : PowerClasses q E →* ((ZMod p)ˣ → PowerClasses q (T q K)) :=
  MonoidHom.pi fun d => powerMap q (small E h hw d)

private theorem composed {A B C : Type} [Field A] [Field B] [Field C]
    (q : ℕ) (u : B →+* C) (v : A →+* B) :
    powerMap q (u.comp v) = (powerMap q u).comp (powerMap q v) := by
  ext
  rfl

omit [Algebra (ZMod q) K] in
theorem stable (d : (ZMod p)ˣ) {c : PowerClasses q E} (m : c ∈ space E h) :
    powerMap q (invRoot q K) (powerMap q (small E h hw d) c) =
      powerMap q (small E h hw d) c := by
  have fixed := ((VariableOrbitRoomImages.mem E h c).mp m).2.2
  have comp : (small E h hw d).comp (τ E h).toRingHom =
      (invRoot q K).comp (small E h hw d) :=
    RingHom.ext (VariableOrbitRoomTame.compat E h hw d)
  have t := congrArg (fun f => powerMap q f) comp
  rw [composed,composed] at t
  have e := (DFunLike.congr_fun t c).symm
  simp only [MonoidHom.comp_apply] at e
  rw [e,fixed]

omit [Algebra (ZMod q) K] in
theorem component (d : (ZMod p)ˣ) (c : PowerClasses q E) :
    localMap E h hw i c d = powerMap q (ext q i) (baseMap E h hw c d) := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ c
  rfl

theorem kernel (odd : Odd q) {c : PowerClasses q E} (m : c ∈ space E h) :
    localMap E h hw i c = 1 ↔ baseMap E h hw c = 1 := by
  constructor
  · intro zero
    funext d
    have z := congrFun zero d
    rw [component] at z
    let φ := iterateFrobenius M q (Module.finrank (ZMod q) K)
    exact VariableOrbitRoomDescent.kill (ext q i) (invRoot q K) (invRoot q M)
      (ext q φ) odd (natural q i) (VariableOrbitRayTraceFixed.fixed q i)
      (natural q φ) (VariableOrbitRayTraceFixed.descend q i)
      (ξ_primitive q M) (VariableOrbitRoomTame.root q M) (stable E h hw d m) z
  intro zero
  funext d
  rw [component,zero,Pi.one_apply,map_one,Pi.one_apply]

#print axioms stable
#print axioms component
#print axioms kernel

end
end Proofs.Beal.VariableOrbitRoomKernel
