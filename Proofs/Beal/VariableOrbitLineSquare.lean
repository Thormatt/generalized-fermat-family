module

public import Proofs.Beal.VariableOrbitLineRank
public import Proofs.Beal.VariableOrbitLineCorank
public import Proofs.Beal.VariableOrbitLineTable
import Mathlib.Tactic

/-! # A visible derivative and a square-divisibility test give a one-dimensional bound -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLineSquare
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableAwayFields (Range j)
open VariableOrbitRankInvolutions (τ)
open VariableOrbitRankRadical (localMap group)
open VariableOrbitRankAudit (count)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitRoom (radical)
open VariableOrbitRoomImages (space)
open scoped Classical
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 240000
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q] (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K) (i : K →+* M)
    [ho : Fact (Odd q)]
local notation "θ" => j E h
local notation "τ₀" => powerMap q (RingEquiv.toRingHom (τ E h))
open VariableOrbitCMDeterminant (delta)
open VariableOrbitRoomJacobi (Table)
open VariableOrbitRoomDifference (score)
open VariableOrbitLineRank (Visible)
variable {ℓ n : ℕ} [Fact ℓ.Prime]

include ord in
theorem bound (laws : Laws) (nd : ¬q^2 ∣ (delta h).natAbs)
    (t : Table (p*q) q ℓ) (ev : Even (n+1)) (low : n+3≤q) (live : score t n w ≠ 0) :
    Finite (radical E h hw i) ∧ Nat.card (radical E h hw i) ≤ q :=
  VariableOrbitLineRank.bound E h hw ord i laws (VariableOrbitLineCorank.bound h E nd)
    (VariableOrbitLineTable.visible E h hw i ho.out t ev low live)

include ord in
theorem one (laws : Laws) (cop : (p:ZMod q)≠1) (test : VariableOrbitLineCorank.Test h)
    (t : Table (p*q) q ℓ) (ev : Even (n+1)) (low : n+3≤q) (live : score t n w ≠ 0) :
    Finite (radical E h hw i) ∧ Nat.card (radical E h hw i) ≤ q :=
  bound E h hw ord i laws ((VariableOrbitLineCorank.criterion h cop).mpr test) t ev low live

#print axioms bound
#print axioms one

end
end Proofs.Beal.VariableOrbitLineSquare
