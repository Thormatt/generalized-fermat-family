module

public import Proofs.Beal.VariableOrbitProjectGlobalDivision
import all Proofs.Beal.VariableKernel
import Mathlib.Tactic

/-! # Split norm criterion for an arbitrary multiset of ordinary ordinates

Each occurrence only needs a nonzero abscissa above it. This permits
combining graphs whose ordinates differ above the same abscissa.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectOrdinates
open Polynomial VariableGraph VariableFunctionNormTransfer VariableKernel
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {L : Type*} [Field L]
local notation "R" => RatFunc L
local notation "f" => (RatFunc.C : L →+* RatFunc L)

def Ordinary (q : ℕ) (d : L) (s : Multiset L) : Prop :=
  ∀ b ∈ s, ∃ x : L, x ≠ 0 ∧ x^q = b^2-d

variable {q : ℕ} {s : Multiset L} {d : L}

theorem away (points : Ordinary q d s) {e : L} (he : e^2 = d) (b : L) (hb : b ∈ s) :
    b-e ≠ 0 := by
  obtain ⟨x,nx,eq⟩ := points b hb
  intro h
  exact pow_ne_zero q nx (by rw [eq,sub_eq_zero.mp h,he,sub_self])

theorem split [CharZero L] [Fact q.Prime] [Fact (Odd q)] (e r : L)
    (hr : IsPrimitiveRoot r q) (he : e^2 = d) (points : Ordinary q d s)
    (ratio : ∃ w : L, w^q = (s.map (fun b => b-e)).prod /
      (s.map (fun b => b+e)).prod) :
    HasNorm q d (algebraMap L[X] R (rootPoly s)) := by
  let A := line e
  let B := line (-e)
  let a (b : L) := constUnit (b-e)
  let c (b : L) := constUnit (b+e)
  have ab : (A : R)*(B : R) = radicand d := by
    dsimp only [A,B]
    rw [line_val,line_val,map_neg,radicand,← he,map_pow]
    ring
  have na := away points he
  have nc (b : L) (hb : b ∈ s) : b+e ≠ 0 := by
    rw [←sub_neg_eq_add]
    exact away points ((neg_sq e).trans he) b hb
  have rel : ∀ b ∈ s, (line b : R) = (A : R) - (a b : R) ∧
      (line b : R) = (B : R) - (c b : R) ∧ (∃ y : Rˣ, a b * c b = y^q) := by
    intro b hb
    obtain ⟨x,nx,eq⟩ := points b hb
    refine ⟨?_,?_,constUnit x,?_⟩
    · simp only [A,a,line_val,const_val (na b hb),map_sub]; ring
    · simp only [B,c,line_val,const_val (nc b hb),map_add,map_neg]; ring
    · apply Units.ext
      have factor : (b-e)*(b+e) = x^q := by rw [eq,←he]; ring
      rw [Units.val_mul,Units.val_pow_eq_pow_val,const_val nx]
      simp only [a,c,const_val (na b hb),const_val (nc b hb),← map_mul,factor,map_pow]
  have witness : ∃ u : Rˣ, (s.map a).prod / (s.map c).prod = u^q := by
    obtain ⟨w,hw⟩ := ratio
    have pw : (((s.map a).prod / (s.map c).prod : Rˣ) : R) = f w ^ q := by
      rw [Units.val_div_eq_div_val,← map_pow,hw,map_div₀]
      exact congrArg₂ (· / ·) (product s _ na) (product s _ nc)
    have nw : w ≠ 0 := by
      intro z
      apply ((s.map a).prod / (s.map c).prod).ne_zero
      rw [pw,z,map_zero,zero_pow (NeZero.ne q)]
    exact ⟨constUnit w,Units.ext (by rw [pw,Units.val_pow_eq_pow_val,const_val nw])⟩
  have hi : Irreducible (X^q-C ((A : R)*(B : R))) := by
    rw [ab]; exact radicand_irreducible q d
  have norm := FortyOneSplitSymbol.norm_of_ratio
    (hr.map_of_injective (RatFunc.C : L →+* R).injective)
    (Fact.out : Odd q) A B hi s a c line rel witness
  have glyph : ((s.map line).prod : R) = algebraMap L[X] R (rootPoly s) := by
    simpa only [eval_X,ordinatePoly,rootPoly] using line_product s X
  rw [ab,glyph] at norm
  exact norm

#print axioms away
#print axioms split

end
end Proofs.Beal.VariableOrbitProjectOrdinates
