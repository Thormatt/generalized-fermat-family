module

public import Proofs.Beal.VariableOrbitCancelIndex
public import Proofs.Beal.VariableOrbitCancelScalar
public import Proofs.Beal.VariableOrbitReverseReduction
import Mathlib.Tactic

/-! # A failed shift gives a root of a scalar-independent polynomial in one algebraic closure -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelClosure
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableCusp
open VariableOrbitReverseReduction (Shift)
open VariableOrbitUniversalShift (row S)
open VariableOrbitCancelBase (cross)
variable {p q v : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "L" => AlgebraicClosure (ZMod q)

theorem branch (ne : p≠q) (bad : ¬ Shift p q) :
    ∃ br : Branch, ∃ w : L, IsPrimitiveRoot w p ∧ aeval w (row p q br)=0 := by
  let _ : NeZero (p:L) := by
    refine ⟨?_⟩
    have nz := (map_ne_zero_iff (algebraMap (ZMod q) L)
      (algebraMap (ZMod q) L).injective).mpr (ZMod.prime_ne_zero q p ne.symm)
    rwa [map_natCast] at nz
  rw [Shift,isCoprime_iff_aeval_ne_zero_of_isAlgClosed (ZMod q) L] at bad
  push Not at bad
  obtain ⟨z,hz,root⟩ := bad
  rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic] at root
  have prim : IsPrimitiveRoot z p := isRoot_cyclotomic_iff.mp root
  rw [S,map_mul,map_mul,mul_eq_zero,mul_eq_zero] at hz
  rcases hz with (a|b)|c
  · exact ⟨.axis,z,prim,a⟩
  · exact ⟨.unramified,z,prim,b⟩
  exact ⟨.ramified,z,prim,c⟩

theorem witness (ne : p≠q) (small : v+1<p) (wide : p ≤ v * orderOf (q:ZMod p))
    (bad : ¬ Shift p q) :
    ∃ (br : Branch) (a b : ℕ), 0<a ∧ a<b ∧ b≤v+1 ∧
      ∃ z : L, IsPrimitiveRoot z p ∧ aeval z (cross q br a b) = 0 := by
  obtain ⟨br,w,hw,zero⟩ := branch ne bad
  obtain ⟨a,b,pos,lt,le,z,prim,x,y⟩ :=
    VariableOrbitCancelIndex.witness ne small wide hw (row p q br) zero
  exact ⟨br,a,b,pos,lt,le,z,prim,VariableOrbitCancelScalar.zero x y⟩

#print axioms witness

end
end Proofs.Beal.VariableOrbitCancelClosure
