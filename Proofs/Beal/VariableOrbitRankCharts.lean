module

public import Proofs.Beal.VariableOrbitRankFour
public import Proofs.Beal.VariableOrbitRankRationalLower
public import Proofs.Beal.VariableOrbitRankCertified
public import Proofs.Beal.VariableOrbitRankAxis
import Mathlib.Tactic

/-! # The axis, two infinity configurations and rational diagonal all force a large class group -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankCharts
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
variable (laws : Laws) (geo : Geometry E h hw i gen d) (ψ : L →* A)
  (inj : Function.Injective (fun y : L => y^q))
  (ker : ∀ x, d.red x=1 → ∃ z, x=z^q)
  (zero : ∀ x, ψ (d.loc x)=1) (ann : ∀ y, ψ y ^ q=1)
  (rank : Nat.card (mixed E h) ≤ q)

open VariableOrbitRankFour (Realized)
open VariableOrbitRankKlein (orbit)
open VariableOrbitRankOrbit (tangent)
open VariableOrbitRankDifference (gap)
open VariableOrbitRankLeading (Reads)
open VariableOrbitJacobiLinear (Certificate)
open VariableAmbient VariableIntegral VariableOrbitProjectOrder
open VariableOrbitProjectResidue (red)

def Inputs {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {K : Type} [Field K] [Finite K]
    [CharP K q] [Algebra (ZMod q) K] (w : K) (loc : G →* L) (ψ : L →* A) : Prop :=
  ∃ (m : ℕ) (c : K), c≠0 ∧ (
    Realized (q:=q) loc ψ m (fun j => c * VariableOrbitRankAxis.value w
      (VariableOrbitRankAxis.labels p j)) ∨
    Realized (q:=q) loc ψ m (fun j => c * orbit (tangent w) (1:ZMod p) 3 4 12 j) ∨
    Realized (q:=q) loc ψ m (fun j => c * orbit (tangent w) (1:ZMod p) 12 4 3 j) ∨
    ∃ r : A →* PowerClasses q (T q K), ∀ j, ∃ x y, loc x=y^(q^m) ∧
      Reads q (red q K) (1-xiOrder q K) (r (ψ y))
        (gap q c (VariableOrbitRankRational.value w (VariableOrbitRankRational.labels p j))))

include ord laws geo inj ker zero ann rank

theorem obstruction (big : 32<p) (large : 2<q) {l : ℕ → ℕ}
    (base : Certificate q (-1:(ZMod p)ˣ) l)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p) = p-1)
    (inputs : Inputs (p:=p) (q:=q) w d.loc ψ) : False := by
  obtain ⟨m,c,nc,read⟩ := inputs
  have infinity := VariableOrbitRankCertified.scaled hw big h.ne.symm large base degree size nc
  rcases read with ax|one|two|rat
  · exact VariableOrbitRankFour.obstruction E h hw ord i gen d laws geo ψ inj ker zero ann rank
      (VariableOrbitRankAxis.half hw big h.ne.symm degree size nc) ax
  · exact VariableOrbitRankFour.obstruction E h hw ord i gen d laws geo ψ inj ker zero ann rank
      infinity.1 one
  · exact VariableOrbitRankFour.obstruction E h hw ord i gen d laws geo ψ inj ker zero ann rank
      infinity.2 two
  obtain ⟨r,roots⟩ := rat
  obtain ⟨fin,small⟩ := VariableOrbitRankObstruction.first E h hw ord i gen d laws geo rank
  exact small.not_ge (VariableOrbitRankRationalLower.witt d.loc d.red ψ inj ker zero ann
    r nc hw big h.ne.symm large base degree size roots)

#print axioms obstruction

end
end Proofs.Beal.VariableOrbitRankCharts
