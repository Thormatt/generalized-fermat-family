module

public import Proofs.Beal.VariableGraph
import all Proofs.Beal.VariableGraph
import Mathlib.Tactic

/-! # Mapping a quadratic interpolation graph to a pair of point classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftGraph
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableCover VariableMumford VariableLocalization VariableGraph
variable {k : Type*} [Field k] {L : Type*} [Field L] {q : ℕ} {d : k} {D : L}


theorem mapped [NeZero q] [IsDedekindDomain (Cover q d)] [IsDedekindDomain (Cover q D)]
    (i : k →+* L) (m : i d=D) (u v : k[X]) :
    classMap q i m (ClassGroup.mk0 (graphIdeal q d u v)) =
      ClassGroup.mk0 (graphIdeal q D (u.map i) (v.map i)) := by
  rw [classMap,ClassGroup.map_mk0]
  exact congrArg ClassGroup.mk0 (Subtype.ext (graph_map i m u v))

private theorem linear {x y : L} (h : x^q=y^2-D) {v : L[X]} (e : v.eval x=y) :
    graph q D (X-C x) v=pointIdeal x y h := by
  subst y
  exact graph_linear _ _ h

private theorem root {x y : L} (h : x^q=y^2-D) {v : L[X]} (e : v.eval x=y) :
    X-C x ∣ branchPolynomial q (-D)-v^2 := by
  rw [dvd_iff_isRoot,IsRoot.def]
  simp only [branchPolynomial,eval_sub,eval_pow,eval_X,eval_C,e,h]
  ring

/-- The polynomial v need only take the two prescribed ordinate values. -/
theorem split [NeZero q] [CharZero L] [IsDedekindDomain (Cover q D)] {x y x' y' : L} (ne : x'≠x)
    (h : x^q=y^2-D) (h' : x'^q=y'^2-D) {u v : L[X]}
    (eq : u=(X-C x)*(X-C x')) (e : v.eval x=y) (e' : v.eval x'=y') :
    ClassGroup.mk0 (graphIdeal q D u v) =
      pointIdealClass x y h * pointIdealClass x' y' h' := by
  have cp : IsCoprime (X-C x) (X-C x') := by
    apply ((irreducible_X_sub_C x).isCoprime_or_dvd _).resolve_right
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_X,eval_C,sub_eq_zero]
    exact Ne.symm ne
  have cv := cp.mul_dvd (root h e) (root h' e')
  have fact := graph_mul _ _ _ cv (.inl cp) two_ne_zero
  have prod := congrArg (Ideal.map (fromCurve q D)) fact
  rw [Ideal.map_mul] at prod
  change graph q D (X-C x) v * graph q D (X-C x') v =
    graph q D ((X-C x)*(X-C x')) v at prod
  rw [linear h e,linear h' e'] at prod
  rw [eq,pointIdealClass,pointIdealClass,←map_mul]
  exact congrArg ClassGroup.mk0 (Subtype.ext prod.symm)

#print axioms mapped
#print axioms split

end
end Proofs.Beal.VariableOrbitShiftGraph
