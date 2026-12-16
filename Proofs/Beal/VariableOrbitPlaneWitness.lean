module

public import Proofs.Beal.VariableOrbitMassFailure
import Mathlib.Tactic

/-! # A common-root witness for distinct primes in either order -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneWitness
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitMassIntegral (F rational)
open VariableOrbitBridgeHeight (scale)
open VariableOrbitBernoulliRows (form_red)
open VariableOrbitBernoulliIntegral (Red)
open VariableOrbitBernoulliPolynomial (RedPoly)
open VariableOrbitBernoulliParity (col)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitProgressionConvolution (M)
open VariableOrbitMassNonzero (Norm)
open VariableOrbitMassFailure (half force)
variable {p q n : ℕ} [Fact p.Prime] [hq : Fact q.Prime]

/-- The integral lift reduces to a scalar multiple of the row. The implication
from row failure to a common root does not need to cancel this scalar. -/
theorem reduced (g : (ZMod p)ˣ) (ne : p≠q) (hn : 0<n) (lt : n<q) :
    (F g n).map (Int.castRingHom (ZMod q)) = C (scale p n : ZMod q) * col q g n := by
  have h : RedPoly q ((F g n).map (Int.castRingHom ℚ))
      (C (scale p n : ZMod q) * col q g n) := by
    rw [rational g hn]
    exact (RedPoly.C (Red.natCast _)).mul (form_red ne hn lt)
  ext i
  have e := h i
  simp only [coeff_map,Int.coe_castRingHom] at e ⊢
  exact (Red.intCast _).unique e

theorem witness {g : (ZMod p)ˣ} (large : 2<p) (gt : 2<q) (ne : p≠q)
    (gen : orderOf g=p-1) (odd : Odd n) (small : n<q) (bad : ¬ row p q n ∣ M p q) :
    ∃ d : ℕ, 0 < d ∧ (∃ m : ℕ, Odd m ∧ (p-1)/2=d*m) ∧
      (q:ℤ)^orderOf (q:ZMod (2*d)) ∣ Norm g n d := by
  let L := AlgebraicClosure (ZMod q)
  have qo := hq.out.odd_of_ne_two gt.ne'
  have fail : ¬ IsCoprime (col q g n) (X^((p-1)/2)+1) :=
    fun yes => bad ((VariableOrbitBernoulliOdd.criterion large qo gen _).mpr yes)
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (ZMod q) L] at fail
  push Not at fail
  obtain ⟨z,hz,hr⟩ := fail
  have neg : (-1:L)≠1 := by
    intro e
    have s : (2:L)=0 := by
      rw [←one_add_one_eq_two]
      exact (congrArg (·+(1:L)) e.symm).trans (neg_add_cancel _)
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) gt
      ((CharP.cast_eq_zero_iff L q _).mp (by simpa))
  simp only [map_add,map_pow,aeval_X,map_one,add_eq_zero_iff_eq_neg] at hr
  obtain ⟨d,dp,ord,shape,root⟩ := half (by omega) neg hr
  refine ⟨d,dp,shape,force ord dp (F g n) root ?_⟩
  have f : (algebraMap (ZMod q) L).comp (Int.castRingHom (ZMod q))=Int.castRingHom L :=
    Subsingleton.elim _ _
  rw [←f,←Polynomial.map_map,reduced g ne odd.pos small,
    eval_map,←aeval_def,map_mul,hz,mul_zero]

#print axioms reduced
#print axioms witness

end
end Proofs.Beal.VariableOrbitPlaneWitness
