module

public import Proofs.Beal.VariableOrbitUniversalShift
public import Proofs.Beal.VariableOrbitJacobiFamily
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! # Recover every visibility condition by a cyclotomic gcd -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalCyclotomic
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableSplitWitt
open VariableOrbitUniversalShift (S every)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "K" => GaloisField q (orderOf (q:ZMod p))

variable (h : VariableAwayFields.Range p q) (odd : Odd q)

def Visible (h : VariableAwayFields.Range p q) (odd : Odd q) : Prop :=
  ∀ br {w : K} (hw : IsPrimitiveRoot w p), Shift h br odd hw

include h

theorem split (f : Q[X]) :
    IsCoprime f (cyclotomic p Q) ↔
    ∀ w : K, IsPrimitiveRoot w p → eval w (f.map (algebraMap Q K)) ≠ 0 := by
  obtain ⟨z,hz⟩ := VariableOrbitJacobiFamily.root h
  rw [←Polynomial.isCoprime_map (algebraMap Q K),map_cyclotomic,
    cyclotomic_eq_prod_X_sub_primitiveRoots hz,IsCoprime.prod_right_iff]
  refine forall_congr' fun w => ?_
  rw [mem_primitiveRoots hp.out.pos]
  refine forall_congr' fun _ => ?_
  rw [isCoprime_comm,(irreducible_X_sub_C _).coprime_iff_not_dvd,dvd_iff_isRoot]
  rfl

theorem separate : IsCoprime (X^(p-1)-1:Q[X]) (cyclotomic p Q) := by
  rw [split h]
  intro w hw
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one,
    eval_sub,eval_pow,eval_X,eval_one,sub_ne_zero]
  intro e
  have d := hw.dvd_of_pow_eq_one _ e
  exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.out.one_lt)
    (Nat.sub_lt hp.out.pos one_pos) d

theorem criterion : IsCoprime (S p q) (cyclotomic p Q) ↔ Visible h odd := by
  rw [split h]
  constructor
  · intro ok br w hw
    exact (every h odd hw).mp (ok w hw) br
  intro ok w hw
  exact (every h odd hw).mpr (fun br => ok br hw)

#print axioms split
#print axioms separate
#print axioms criterion

end
end Proofs.Beal.VariableOrbitUniversalCyclotomic
