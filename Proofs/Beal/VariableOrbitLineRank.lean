module

public import Proofs.Beal.VariableOrbitRoomImages
import Mathlib.Tactic

/-! # One visible signed virtual class cuts the radical bound by a factor of q -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLineRank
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

omit ho in
theorem inj {U : Type*} [CommGroup U] {a : U} (tors : a^q=1) (live : a≠1) :
    Function.Injective (fun k : Fin q => a^k.val) := by
  have o : orderOf a = q := orderOf_eq_prime tors live
  intro x y e
  apply Fin.ext
  refine pow_injOn_Iio_orderOf (x:=a) ?_ ?_ e
  · exact Set.mem_Iio.mpr (o.symm ▸ x.isLt)
  exact Set.mem_Iio.mpr (o.symm ▸ y.isLt)

def Visible : Prop := ∃ c ∈ space E h, localMap E h hw i c ≠ 1

include ord in
theorem budget (laws : Laws) (vis : Visible E h hw i) :
    Finite (radical E h hw i) ∧
      q * Nat.card (radical E h hw i) ≤ (count E h)^2 := by
  obtain ⟨c,m,nz⟩ := vis
  have a : Function.Injective (fun k : Fin q => localMap E h hw i (c^k.val)) := by
    simp only [map_pow]
    exact inj (a:=localMap E h hw i c) (q:=q) (by rw [←map_pow,VariableKernel.classes_exponent,map_one]) nz
  have b := VariableOrbitRoomImages.bound E h hw ord i laws
    (fun k : Fin q => c^k.val) (fun k => (space E h).pow_mem m _) a
  rw [Nat.card_fin] at b
  exact b

include ord in
theorem bound (laws : Laws) (rank : count E h ≤ q) (vis : Visible E h hw i) :
    Finite (radical E h hw i) ∧ Nat.card (radical E h hw i) ≤ q := by
  obtain ⟨fin,b⟩ := budget E h hw ord i laws vis
  have e := b.trans (Nat.pow_le_pow_left rank 2)
  rw [sq] at e
  exact ⟨fin,Nat.le_of_mul_le_mul_left e hq.out.pos⟩

#print axioms inj
#print axioms budget
#print axioms bound

end
end Proofs.Beal.VariableOrbitLineRank
