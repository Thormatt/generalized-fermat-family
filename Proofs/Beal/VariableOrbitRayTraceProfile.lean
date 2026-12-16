module

public import Proofs.Beal.VariableOrbitRayTraceScale
public import Proofs.Beal.VariableOrbitRayOddUnrestricted
public import Proofs.Beal.VariableOrbitRayOddBoth
import Mathlib.Tactic

/-! # Exact arithmetic tests for all three branch profiles in arbitrary residue degree -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceProfile
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCusp (Branch)
open VariableOrbitRayObstruction (Relations)
open VariableOrbitRayTraceScale (profile)
open VariableOrbitRayAxisRows (row)
open VariableOrbitRayOddCorrelation (corr)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod q) K] {w : K}
local notation "D" => Module.finrank (ZMod q) K

def Axis (p q d : ℕ) [Fact p.Prime] : Prop :=
  ∃ v : ZMod p, ¬ (q:ℤ) ∣ row p ((q:ZMod p).val) d (q:ZMod p) v

def Infinity (p q d : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  ∃ v : ZMod p, corr q d v≠0

theorem both (hw : IsPrimitiveRoot w p) (ne : p≠q) :
    (∀ br : Branch, ¬ Relations (profile (p:=p) q br w)) ↔ Axis p q D ∧ Infinity p q D := by
  have short : VariableOrbitRayAxisLaurent.short q (q:ZMod p).val p :=
    Or.inl (ZMod.natCast_zmod_val _).symm
  have ax : ¬ Relations (profile (p:=p) q .axis w) ↔ Axis p q D := by
    unfold Axis
    exact (not_congr (VariableOrbitRayAxisTest.criterion hw short rfl)).trans not_forall
  have inf := VariableOrbitRayOddUnrestricted.iff_nonzero hw ne
  constructor
  · intro h
    exact ⟨ax.mp (h .axis),inf.mp (h .unramified)⟩
  · rintro ⟨h,k⟩ br
    cases br with
    | axis => exact ax.mpr h
    | _ => exact inf.mpr k

theorem automatic (hw : IsPrimitiveRoot w p) (ne : p≠q) (large : 2<p)
    (cop : q.Coprime (p-1)) (odd : Odd D) (short : D<q) : Infinity p q D :=
  (VariableOrbitRayOddUnrestricted.iff_nonzero hw ne).mp
    (VariableOrbitRayOddBoth.obstruction hw large ne cop odd short)

#print axioms both
#print axioms automatic

end
end Proofs.Beal.VariableOrbitRayTraceProfile
