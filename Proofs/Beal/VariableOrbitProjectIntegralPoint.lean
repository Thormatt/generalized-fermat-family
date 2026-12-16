module

public import Proofs.Beal.VariableOrbitProjectWittDigit
public import Proofs.Beal.VariableOrbitRayTraceBranch
import Mathlib.Tactic

/-! # The integral normalized ordinate and its leading digit at every required embedding -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectIntegralPoint
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableAmbient VariableWitt VariableIntegral VariableOrbitProjectOrder
  VariableOrbitProjectComplete VariableOrbitProjectResidue
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [CharP K q] {w : K} {D S : ℤ}
local notation "O" => order q K
local notation "L" => T q K
local notation "ι" => algebraMap O L
local notation "r₀" => red q K
open VariableOrbitRayTraceBranch (small)
open VariableOrbitRayOrbitSum (primitive)
open VariableAwayFields (Range z)
open VariableAwayAssembly (f_z)

variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q) (hw : IsPrimitiveRoot w p)
    (large : 2<q) (deg : 1 < orderOf (q:ZMod p)) (nd : ¬ (q:ℤ) ∣ D) (ns : ¬ (q:ℤ) ∣ S)

/-- Y divided by the positive branch parameter. -/
def normalized (E : Type) [Field E] (z : E) (N S : ℤ) := (N:E)/S*((1-z)/(1+z))

include large deg nd ns in
theorem at_place (t : (ZMod p)ˣ) {N : ℤ} {m : ℕ} (eq : N=(q:ℤ)^m*D) :
    ∃ v y : O, y=(q:O)^m*v ∧
      small E h hw t (normalized E (z E h) N S)=ι y ∧ r₀ v≠r₀ v^q := by
  have prim := VariableOrbitRayOrbitSum.primitive hw t.ne_zero
  obtain ⟨v,ev,live⟩ := VariableOrbitProjectWittDigit.leading h.odd large prim deg nd ns
  refine ⟨v,(q:O)^m*v,rfl,?_,live⟩
  have zt : small E h hw t (z E h)=Z q (VariableOrbitRayOrbitSum.phase w (t:ZMod p)) := f_z E h prim
  rw [normalized,eq,map_mul,map_div₀,map_div₀,map_sub,map_add,zt,map_one,map_intCast,map_intCast,
    Int.cast_mul,Int.cast_pow,Int.cast_natCast,map_mul,map_pow,map_natCast,ev]
  ring

#print axioms at_place

end
end Proofs.Beal.VariableOrbitProjectIntegralPoint
