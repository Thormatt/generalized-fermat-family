module

public import Proofs.Beal.VariableOrbitRoomEval
public import Proofs.Beal.VariableOrbitRoomScalar
public import Proofs.Beal.VariableOrbitRoomSingle
import Mathlib.Tactic

/-! # A finite test for local movement from one projected polynomial value -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomJet
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableAmbient VariableIntegral
open VariableExclusion (powerClass)
open VariableOrbitRoomEval (localCross Test)
open VariableOrbitWittInclude (ext root teich)
open VariableOrbitRoomFrob (lift)
open VariableOrbitProjectResidue (red)

variable {p q : ℕ} [Fact q.Prime] {K : Type} [Field K] [Finite K] [CharP K q]
    {F : ℤ[X]} {u : K}
set_option maxHeartbeats 2600000
set_option maxRecDepth 7800
set_option synthInstance.maxHeartbeats 190000

theorem obstruction (test : Test p q F u) :
    ¬ ∃ b : T q K, b^q=(localCross p q F (u^q) u : T q K) / (localCross p q F u (u^q) : T q K) := by
  intro pow
  have nonzero : red q K (localCross p q F u (u^q)) ≠ 0 := by
    rw [VariableOrbitRoomEval.red_cross]
    exact test.1
  have eq := VariableOrbitRoomScalar.equation nonzero pow
  simp only [VariableOrbitRoomEval.red_cross,VariableOrbitRoomEval.reduce_cross] at eq
  exact test.2 eq

def value (p q : ℕ) [Fact q.Prime] {K : Type} [Field K] [Finite K] [CharP K q]
    (F : ℤ[X]) (u : K) : T q K :=
  VariableOrbitRoomEval.pair q F (Z q u) (ξ q K) /
    VariableOrbitRoomEval.pair q F (Z q u ^ (p-1)) (ξ q K)

local notation "φ" => ext q (frobenius K q)

theorem ratio (p q : ℕ) [Fact q.Prime] {K : Type} [Field K] [Finite K] [CharP K q]
    (F : ℤ[X]) (u : K) :
    ext q (frobenius K q) (value p q F u) / value p q F u =
      (localCross p q F (u^q) u : T q K) / (localCross p q F u (u^q) : T q K) := by
  simp only [value,map_div₀,VariableOrbitRoomEval.pair_map,map_pow,teich,VariableOrbitWittInclude.root,
    frobenius_def,VariableOrbitRoomEval.field_cross,VariableOrbitRoomEval.cross]
  rw [div_div_div_comm]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ac_rfl

theorem moved (test : Test p q F u) (v : (T q K)ˣ) (val : (v:T q K)=value p q F u) :
    lift q K (powerClass q v) ≠ powerClass q v := by
  intro eq
  have trivial : powerClass q (Units.map (φ).toMonoidHom v / v) = 1 := by
    rw [_root_.map_div]
    exact div_eq_one.mpr eq
  obtain ⟨b,hb⟩ := (VariableDetection.trivial_iff _ _).mp trivial
  rw [Units.val_div_eq_div_val] at hb
  change φ (v:T q K) / (v:T q K) = b^q at hb
  rw [val,ratio] at hb
  exact obstruction test ⟨b,hb.symm⟩

#print axioms obstruction
#print axioms ratio
#print axioms moved

end
end Proofs.Beal.VariableOrbitRoomJet
