module

public import Proofs.Beal.VariableSampleMark
public import Proofs.Beal.VariableReverse
import all Proofs.Beal.VariableWeighted
import Mathlib.Tactic

/-! # Weighted cancellation for an arbitrary marked multiset -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicWeighted
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableCusp

variable {R K M : Type*} [CommRing R] [Field K] [CommGroup M]
variable {π : R →+* K} {q g m : ℕ} {x d : R} {f : R → M}
variable [IsDomain R] [CharZero R] [Fact q.Prime] [CharP K q]
variable {I : Type*} [Fintype I]

/-- Append the inverse weighted samples to a multiset whose negative
mark is prescribed. The initial multiset needs no pairwise matching. -/
theorem cancel (hg : 2*g+1=q) (hgpos : 0<g)
    (surj : Function.Surjective π) (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d)
    (hzero : f 0 = 1) (hneg : ∀ t, f (-t) = (f t)⁻¹)
    (v : I → R) (w : I → ℤ) (hm : 1 ≤ m) {T : Multiset R} {u : ℕ → K}
    (stamp : Marked π q (radicand q x d) (factors T) T.card m (-mark g u))
    (mom : ∀ j < g, ∑ i, w i • coordinate q g (π x) (π (v i)) j = u j) :
    ∃ s : Multiset R, Marked π q (radicand q x d) (factors s) s.card m 0 ∧
      (s.map f).prod = (T.map f).prod / (∏ i, f (v i)^w i)^(q^m:ℕ) := by
  obtain ⟨s,p,h⟩ := VariableCusp.weighted_sum hg hgpos surj ker hd hzero hneg v w hm Finset.univ
  have eq : mark g (∑ i, w i • coordinate q g (π x) (π (v i))) = mark g u := by
    apply mark_ext
    intro j hj
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,mom j hj]
  have joined := stamp.mul (CharP.cast_eq_zero K q) p (radicand_fits q x d) hm
  rw [eq,neg_add_cancel] at joined
  refine ⟨T+s,?_,?_⟩
  · rw [factors_add,Multiset.card_add]
    exact joined
  · rw [Multiset.map_add,Multiset.prod_add,h,div_eq_mul_inv]

#print axioms cancel

end
end Proofs.Beal.VariableOrbitRoomCubicWeighted
