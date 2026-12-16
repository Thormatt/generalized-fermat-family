module

public import Proofs.Beal.VariableOrbitShiftMotion
public import Proofs.Beal.VariableOrbitShiftSolves
public import Proofs.Beal.VariableOrbitShiftReady
public import Proofs.Beal.VariableOrbitShiftRelations
public import Proofs.Beal.VariableOrbitRayLinux
import Mathlib.Tactic

/-! # Exclude the shifted linear powers using a common tame-invariant graph -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftPair
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f real real_compat embed f_embed integers)
open VariableAwayJointDisk (curve beta beta_square scalar)
open VariableSplitWitt (disk TestAt origin)
open VariableSplitWittDisk
open VariableOrbitProjectAxisNormalize (t)
open VariableOrbitRayOrbitSum (phase)
set_option maxHeartbeats 4400000
set_option maxRecDepth 9500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (odd : Odd q)
variable {a b : ℤ} {m : ℕ} {j : ZMod p} {y : B}

local notation "δ" => (2-(v+v⁻¹))
local notation "ε" => Branch.axis
local notation "d₀" => curve E h hv ε
local notation "ι" => algebraMap (VariableAwayFields.k E h) E
local notation "φ" => embed E h hv
local notation "A₀" => real E h hv (D hv)
local notation "B₀" => real E h hv (Branch.axis.scale p q (D hv))
local notation "τ" => VariableAwayFields.j E h
local notation "k₀" => VariableAwayFields.k E h
local notation "θ" => Branch.axis.scale p q δ

variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
local notation "σ₀" => VariableOrbitRayTame.gal h E gen
local notation "δ₀" => VariableOrbitRayTame.delta h E gen
local notation "sd" => VariableOrbitRayCurve.sd E h hv ε gen

open VariableOrbitRayOrbitSum (primitive)
open IsDedekindDomain
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitCompositeKill (Table)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitProjectAxisLinear (Data)
open VariableOrbitShiftFixed (difference)
open VariableSplitWitt (Shift)
variable [Fact (Odd q)]
variable {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p)
variable {r : ℤ} {k : ℕ} {L : ℕ → ℕ}
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
include E hv gen in
theorem contradiction (laws : Laws) (big : 7≤p)
    (degree : orderOf (q:ZMod p)=Module.finrank Q K) (deg : Odd (Module.finrank Q K))
    (test : Certificate q (-1:U) L) (table : Table h.ne.symm)
    (visible : ∀ i : U, Shift h .axis odd (primitive hw i.ne_zero))
    (cop : IsCoprime a b) (depth : (q:ℤ)^2 ∣ b) (data : Data p q k a b v) : False := by
  obtain ⟨j,nj,j1,j2,fail⟩ := VariableOrbitShiftRelations.live hw big degree deg odd test
  obtain ⟨_,_,y,eq⟩ := VariableOrbitProjectAxisNormalize.normalized hv data j nj j1 j2
  obtain ⟨unit,m,r,pos,power,nr⟩ := VariableOrbitShiftDepth.extract cop depth data.hb
  have na : (r:Q)/(a:Q)≠0 := div_ne_zero
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp nr)
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp unit)
  have glob := VariableSplitAssembly.nonsquare E h hv .axis odd hw
  let _ : Fact (Irreducible (branchPoly d₀)) :=
    ⟨irreducible_X_pow_sub_C_of_prime (by decide) glob⟩
  let _ : IsDedekindDomain (Cover q d₀) :=
    cover_dedekind q (fun hz : d₀=0 => glob 0 (by rw [hz];simp))
  refine VariableOrbitShiftSolves.contradiction (m:=m) E h hv odd hw gen
    (difference E h hv odd a b j y) (VariableOrbitShiftFixed.fixed E h hv odd gen a b j y)
    degree (VariableOrbitRayLinux.trace_pq laws.artin p q _ E) fail visible
    (VariableOrbitShiftReady.inputs E h hv hw gen laws degree test table .axis) na ?_
  intro M _ _ _ i solves s inst
  exact VariableOrbitShiftMotion.both E h hv odd (primitive hw s.ne_zero)
    solves unit pos power cop depth data.hb nj eq

#print axioms contradiction

end
end Proofs.Beal.VariableOrbitShiftPair
