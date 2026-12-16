module

public import Proofs.Beal.VariableOrbitMotionPhase
public import Proofs.Beal.VariableOrbitRayMotion
import Mathlib.Tactic

/-! # Remove the endpoint test with a single moving translation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTerminal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitLineDescent (Terminal)
open VariableOrbitAffineEnd (AtEnd)
open VariableOrbitLastPreimage (offset)
variable {I C : Type*} [CommGroup C] {H : I → Type*} [∀ v, CommGroup (H v)]
    (σ : C →* C) (adm : C → Prop) (loc : ∀ v, C →* H v) (t a : ∀ v, H v)

theorem terminal (m : ℕ) (v : I) (ψ : H v →* H v)
    (base : ∀ c, ψ (loc v c)=loc v c) (dir : ψ (t v)=t v)
    (move : ψ (a v)≠a v) : Terminal m σ adm loc t a := by
  intro c _ _ last
  obtain ⟨l,e⟩ := last v
  have eq := congrArg ψ e
  rw [map_div,base,map_zpow ψ (t v),dir,←e] at eq
  exact move ((VariableOrbitMotionPhase.final ψ m).mp
    (show ψ ((a v)^((-1:ℤ)^m))=(a v)^((-1:ℤ)^m) from div_right_inj.mp eq))

open VariableCover VariableLocalization VariableCusp VariableWitt VariableAmbient
open VariableOrbitLastPreimage (offset)
open VariableOrbitSumFrobenius (increment)
variable {q : ℕ} [Fact q.Prime]
    {M : Type*} [Field M] [Finite M] [CharP M q] (i : ZMod q →+* M)
local notation "φ" => VariableOrbitWittInclude.ext q (frobenius M q)
local notation "Dg" => Reads q (ρ q M) (incl q M)
local notation "Q" => ZMod q

theorem moves (odd : Odd q) {s x : M} {u R : Q} {a : PowerClasses q (T q M)}
    (ha : Dg a x) (hs : s≠0) (hu : u≠0) (hr : R≠0)
    (dx : x^q-x= -s*i (u*R)) : powerMap q φ a≠a := by
  intro fix
  have zero := sub_eq_zero.mpr (VariableOrbitMotionDigit.fixed odd ha fix)
  exact mul_ne_zero (neg_ne_zero.mpr hs) ((map_ne_zero i).mpr (mul_ne_zero hu hr))
    (dx.symm.trans zero)

#print axioms terminal
#print axioms moves

end
end Proofs.Beal.VariableOrbitRayTerminal
