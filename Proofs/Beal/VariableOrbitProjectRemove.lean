module

public import Proofs.Beal.VariableSplitGoodGraph
public import Proofs.Beal.VariableOrbitProjectBranch
import all Proofs.Beal.VariableGraph
import Mathlib.Tactic

/-! # Removing all zero abscissae from a reduced graph -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectRemove
open Polynomial VariableCover VariableMumford VariableGraph VariableSplitStable
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

variable {k : Type*} [Field k] [CharZero k] {q : ℕ} [Fact q.Prime]
    {d : k} [IsDedekindDomain (Cover q d)]
local notation "J" => ClassGroup (Cover q d)

/-- Splitting off a single factor X. This includes a multiple root
because the ordinate is nonzero above zero. -/
theorem step {w v : k[X]} (nd : d ≠ 0)
    (cv : (X-C 0)*w ∣ branchPolynomial q (-d)-v^2) :
    ∃ hb : (v.eval 0)^2 = d,
      ClassGroup.mk0 (graphIdeal q d ((X-C 0)*w) v) =
        generator q (v.eval 0) hb * ClassGroup.mk0 (graphIdeal q d w v) := by
  have hv := eval_eq_zero_of_dvd_of_eval_eq_zero cv
    (show Polynomial.eval (0:k) ((X-C (0:k))*w) = (0:k) by simp)
  simp only [branchPolynomial,eval_sub,eval_pow,eval_X,eval_C,zero_pow (NeZero.ne q)] at hv
  have hb : (v.eval 0)^2 = d := by linear_combination -hv
  refine ⟨hb,?_⟩
  have fac := graph_mul (X-C 0) w v cv
    (graph_coprime 0 _ _ (branchPolynomial_squarefree (neg_ne_zero.mpr nd)) cv) two_ne_zero
  have turn := congrArg (Ideal.map (fromCurve q d)) fac
  rw [Ideal.map_mul] at turn
  change graph q d (X-C 0) v * graph q d w v = graph q d ((X-C 0)*w) v at turn
  rw [graph_linear 0 v (VariableSplitFactor.at_branch q hb)] at turn
  rw [generator,pointIdealClass,← map_mul]
  exact congrArg ClassGroup.mk0 (Subtype.ext turn.symm)

theorem strip (r : k) (hr : IsPrimitiveRoot r q) (nd : d ≠ 0)
    (u v : k[X]) (mon : u.Monic) (cv : u ∣ branchPolynomial q (-d)-v^2) :
    ∃ (w : k[X]) (T : J), w.Monic ∧ w.natDegree ≤ u.natDegree ∧ w.eval 0 ≠ 0 ∧
      w ∣ branchPolynomial q (-d)-v^2 ∧ rotateClass r hr.pow_eq_one T = T ∧
      ClassGroup.mk0 (graphIdeal q d u v) * T = ClassGroup.mk0 (graphIdeal q d w v) := by
  by_cases hz : u.eval 0 = 0
  · obtain ⟨w,hw⟩ : X-C 0 ∣ u := dvd_iff_isRoot.mpr hz
    have mw := (monic_X_sub_C 0).of_mul_monic_left (hw ▸ mon : ((X-C 0)*w).Monic)
    have lt : w.natDegree < u.natDegree := by
      rw [hw,natDegree_mul (X_sub_C_ne_zero _) mw.ne_zero,natDegree_X_sub_C]
      omega
    rw [hw] at cv
    obtain ⟨a,T,ma,da,na,ca,fix,eq⟩ :=
      strip r hr nd w v mw ((dvd_mul_left _ _).trans cv)
    obtain ⟨hb,e⟩ := step nd cv
    refine ⟨a,(generator q (v.eval 0) hb)⁻¹*T,ma,da.trans lt.le,na,ca,?_,?_⟩
    · rw [map_mul,map_inv,rotate_generator d r hr,fix]
    rw [hw,e,← eq]
    simp only [←mul_assoc,mul_right_comm _ (ClassGroup.mk0 _) (_⁻¹ : J),
      mul_inv_cancel,one_mul]
  exact ⟨u,1,mon,le_rfl,hz,cv,map_one _,mul_one _⟩
termination_by u.natDegree

theorem reduced [Fact (Odd q)] (r : k) (hr : IsPrimitiveRoot r q) (nd : d ≠ 0) (P : J) :
    ∃ (u v : k[X]) (T : J), u.Monic ∧ u.natDegree ≤ q/2 ∧ u.eval 0 ≠ 0 ∧
      u ∣ branchPolynomial q (-d)-v^2 ∧ rotateClass r hr.pow_eq_one T = T ∧
      P * T = ClassGroup.mk0 (graphIdeal q d u v) := by
  obtain ⟨u,v,mon,deg,_,cv,rfl⟩ := VariableSplitGoodGraph.reduced P
  obtain ⟨w,T,mw,dw,nw,cw,fix,eq⟩ := strip r hr nd u v mon cv
  exact ⟨w,v,T,mw,dw.trans deg,nw,cw,fix,eq⟩

#print axioms step
#print axioms strip
#print axioms reduced
end
end Proofs.Beal.VariableOrbitProjectRemove
