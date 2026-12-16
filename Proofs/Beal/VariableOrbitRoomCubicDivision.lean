module

public import Proofs.Beal.VariableOrbitRoomCubicWeighted
public import Proofs.Beal.VariableSplitDivision
import Mathlib.Tactic

/-! # Exact division of the multiset class -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicDivision
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableCusp VariableCover Finset

variable {R L k : Type*} [CommRing R] [IsDomain R] [CharZero R]
variable [Field L] [Field k] [CharZero k] {π : R →+* L} {ι : R →+* k}
variable {q g m : ℕ} [Fact q.Prime] [CharP L q] [IsAdicComplete (Ideal.span {(q:R)}) R]
variable {x d : R} {S : R → R} [IsDedekindDomain (Cover q (ι d))]
variable {I : Type*} [Fintype I]

variable {T : Multiset R} {u : ℕ → L}

/-- The correction contributes only ratios at parameters with equal
residues, with a separate choice of centers b. -/
theorem corrected_division (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ y, π y = 0 ↔ (q:R) ∣ y) (hd : (q:R) ∣ x^q+d)
    (hι : Function.Injective ι) (hs : ∀ y, (S y)^2 = (radicand q x d).eval y)
    (hr : ∀ y, (q:R) ∣ S y - 1) (v : I → R) (w : I → ℤ)
    (b : Fin g → R) (hb : Function.Injective (fun i => π (b i)^2))
    (hm : 1 ≤ m)
    (stamp : Marked π q (radicand q x d) (factors T) T.card m (-mark g u))
    (mom : ∀ j < g, ∑ i, w i • coordinate q g (π x) (π (v i)) j = u j) :
    ∃ a : Fin g → R, (∀ i, π (a i) = π (b i)) ∧
      (T.map (pointClass hι hs)).prod =
        ((∏ i, pointClass hι hs (v i)^w i) *
          ∏ i, (pointClass hι hs (b i) / pointClass hι hs (a i)))^(q^m:ℕ) := by
  have : Fact (Odd q) := ⟨g,hg.symm⟩
  obtain ⟨s,p,h⟩ := VariableOrbitRoomCubicWeighted.cancel hg hgpos surj ker hd (pointClass_zero hι hs)
    (pointClass_neg hι hs hr) v w hm stamp mom
  obtain ⟨a,P,Q,ha,sh,e⟩ := padded_limit hg hgpos surj ker (CharP.cast_eq_zero L q) b hb
    (radicand_unit ker hd) (radicand_fits q x d) hm p
  have principal := principal_of_exact hι hs hr sh e
  rw [padded_prod _ (pointClass_neg hι hs hr)] at principal
  refine ⟨a,ha,?_⟩
  rw [mul_pow,mul_comm,prod_div_distrib]
  exact div_eq_iff_eq_mul.mp (h.symm.trans (div_eq_one.mp principal))

#print axioms corrected_division

end
end Proofs.Beal.VariableOrbitRoomCubicDivision
