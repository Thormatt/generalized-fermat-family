module

public import Proofs.Beal.VariableOrbitSlopeCriterion
public import Proofs.Beal.VariableOrbitSlopeRecover
public import Proofs.Beal.VariableOrbitSlopeRoots
public import Mathlib.RingTheory.Coprime.Lemmas
import all Proofs.Beal.VariableOrbitSweepSlopeLift
import Mathlib.Tactic

/-! # Exact trace criterion for the cross condition before the homogeneous test -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeExact
open Polynomial Finset VariableSlope VariableCrossBuckets
open VariableOrbitSlopeChebyshev (U trace)
open VariableOrbitSlopeCommon (Test common)
open VariableOrbitSlopeTrace (column active)
open VariableOrbitSlopeQuotient (π)
open VariableOrbitSlopeRoots (generator point seed valid factor)
noncomputable section
set_option maxHeartbeats 1250000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "R" => ZMod (q^2)
local notation "Q" => ZMod q

theorem unique (ne : q≠p) (po : Odd p) {t u : R}
    (ht : cyclotomic p R ∣ crossDifference q 1 t)
    (hu : cyclotomic p R ∣ crossDifference q 1 u) (eq : π q t=π q u) : t=u := by
  have h := VariableOrbitSweepSlopeLift.difference ne po (t:=t) (u:=u) eq
  rw [bucket_zero ne ht,bucket_zero ne hu,sub_self,eq_comm,sub_eq_zero] at h
  exact h

theorem realized (ne : q≠p) (po : Odd p) (odd : Odd q) {x : Q}
    (hx : (U ((q-1)/2)).eval x=0) (hy : (common p q).eval x=0) :
    ∃ u : Q, trace u=x ∧ u≠0 ∧ u≠1 ∧ u≠ -1 ∧
      ∃ t : R, π q t=u ∧ cyclotomic p R ∣ crossDifference q 1 t := by
  obtain ⟨g,hg⟩ := generator q
  rw [factor hg odd,eval_prod,Finset.prod_eq_zero_iff] at hx
  obtain ⟨i,_,e⟩ := hx
  rw [eval_sub,eval_X,eval_C,sub_eq_zero] at e
  subst x
  obtain ⟨nz,ne1,neg⟩ := valid hg i
  refine ⟨seed g i,rfl,nz,ne1,neg,VariableOrbitSlopeRecover.lift ne po odd nz ?_⟩
  exact (VariableOrbitSlopeCommon.roots (p:=p) (active p q) (point g i)).mp hy

omit hp in
theorem test (odd : Odd q) : Test p q ↔ IsCoprime (U ((q-1)/2)) (common p q) := by
  refine ⟨fun ok => ?_,VariableOrbitSlopeCommon.coprime⟩
  obtain ⟨g,hg⟩ := generator q
  rw [factor hg odd]
  apply IsCoprime.prod_left
  intro i _
  rw [(irreducible_X_sub_C _).coprime_iff_not_dvd,dvd_iff_isRoot]
  obtain ⟨nz,ne1,neg⟩ := valid hg i
  exact VariableOrbitSlopeCommon.iff_common.mp ok (point g i)
    (VariableOrbitSlopePeriod.root odd nz ne1 neg)

theorem criterion (ne : q≠p) (po : Odd p) (odd : Odd q) :
    IsCoprime (U ((q-1)/2)) (common p q) ↔
      ∀ t : R, cyclotomic p R ∣ crossDifference q 1 t → t=0 ∨ t=1 ∨ 1+t=0 := by
  rw [←test odd]
  refine ⟨fun ok _ => VariableOrbitSlopeCriterion.forced ne po odd ok, fun ok => ?_⟩
  apply VariableOrbitSlopeCommon.iff_common.mpr
  intro x hx hy
  obtain ⟨u,_,nz,ne1,neg,t,e,hd⟩ := realized ne po odd hx hy
  rcases ok t hd with ht|ht|ht
  · exact nz (e.symm.trans (by rw [ht,map_zero]))
  · exact ne1 (e.symm.trans (by rw [ht,map_one]))
  rw [add_eq_zero_iff_eq_neg'] at ht
  exact neg (e.symm.trans (by rw [ht,map_neg,map_one]))

theorem automatic (po : Odd p) (odd : Odd q) (lt : p<q)
    (ok : VariableOrbitSlopeLength.Enough p (q/p) (q%p)) :
    IsCoprime (U ((q-1)/2)) (common p q) := by
  obtain ⟨_,_,_,w⟩ := VariableOrbitSlopeLength.exists_window hp.out.pos lt.le ok
  exact (criterion lt.ne.symm po odd).mpr (fun _ => VariableOrbitSlopeBound.interval po odd lt w)

#print axioms unique
#print axioms realized
#print axioms test
#print axioms criterion
#print axioms automatic

end
end Proofs.Beal.VariableOrbitSlopeExact
