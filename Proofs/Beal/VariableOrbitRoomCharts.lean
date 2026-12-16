module

public import Proofs.Beal.VariableOrbitRoom
import Mathlib.Tactic

/-! # Every chart needs at least three dimensions of locally trivial radicals -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCharts
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableClassAction (action)
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitWittInclude (ext)
open VariableOrbitProjectZero (Virtual)
open VariableOrbitRankInvolutions (τ)
open VariableOrbitRankSplit (both plus minus direct dual)
open scoped Classical IsMulCommutative
set_option maxHeartbeats 3500000
set_option maxRecDepth 8500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q]
    (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (i : K →+* M)
local notation "θ" => VariableAwayFields.j E h
local notation "τ₀" => powerMap q (RingEquiv.toRingHom (τ E h))
open VariableOrbitRankRadical (localMap group)
open VariableOrbitRayAuxArtin (Laws)
variable [ho : Fact (Odd q)]


open VariableOrbitRankEligible (Data)
open VariableOrbitRankGlobal (Division)
open VariableOrbitRankFiltration (F W)
open VariableOrbitRankCyclotomic (mixed)
open VariableOrbitRayTame (gal)
open VariableSplitThirdChain (D)
variable {G J L C A : Type*} [CommGroup G] [CommGroup J] [CommGroup L] [CommGroup C] [CommGroup A]
  {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
  (d : Data G J L C (PowerClasses q E) ((ZMod p)ˣ → PowerClasses q (T q M)))
local notation "σ₀" => AlgEquiv.toRingEquiv (gal h E gen)

open VariableOrbitRankSpecialize (Geometry)
variable (small : VariableOrbitRoom.Small E h) (geo : Geometry E h hw i gen d) (ψ : L →* A)
  (inj : Function.Injective (fun y : L => y^q))
  (ker : ∀ x, d.red x=1 → ∃ z, x=z^q)
  (zero : ∀ x, ψ (d.loc x)=1) (ann : ∀ y, ψ y ^ q=1)


open VariableOrbitRankCharts (Inputs)
open VariableOrbitJacobiLinear (Certificate)
include ord small geo inj ker zero ann

theorem obstruction (big : 32<p) (large : 2<q) {l : ℕ → ℕ}
    (base : Certificate q (-1:(ZMod p)ˣ) l)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p) = p-1)
    (inputs : Inputs (p:=p) (q:=q) w d.loc ψ) : False := by
  obtain ⟨m,c,nc,read⟩ := inputs
  obtain ⟨fin,lt⟩ := small hw ord i
  have compat := VariableOrbitRankSpecialize.compatible E h hw i gen d geo
  obtain ⟨first,bnd⟩ := VariableOrbitRankGlobal.bound d compat geo.divide fin
  obtain ⟨last,wle⟩ := VariableOrbitRankGlobal.endpoint d compat geo.divide fin ψ
    inj ker zero ann m
  have high := (wle.trans_lt lt).not_ge
  have infinity := VariableOrbitRankCertified.scaled hw big h.ne.symm large base degree size nc
  rcases read with ax|one|two|rat
  · exact high (VariableOrbitRankFour.lower ψ d.loc
      (VariableOrbitRankAxis.half hw big h.ne.symm degree size nc) ax)
  · exact high (VariableOrbitRankFour.lower ψ d.loc infinity.1 one)
  · exact high (VariableOrbitRankFour.lower ψ d.loc infinity.2 two)
  obtain ⟨r,roots⟩ := rat
  exact (bnd.trans_lt lt).not_ge (VariableOrbitRankRationalLower.witt d.loc d.red ψ inj ker zero ann
    r nc hw big h.ne.symm large base degree size roots)

#print axioms obstruction

end
end Proofs.Beal.VariableOrbitRoomCharts
