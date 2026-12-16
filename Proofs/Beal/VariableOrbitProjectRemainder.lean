module

public import Proofs.Beal.VariableOrbitProjectAffine
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-! # Lifting modulo monic polynomials that depend on the unknowns -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectRemainder
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectVandermonde VariableOrbitProjectInterpolation
open VariableOrbitProjectAffine Polynomial

variable {R K : Type*} [CommRing R] {g : ℕ}

theorem keep (P : R[X]) {n j : ℕ} (lt : j < n) :
    (P %ₘ X^n).coeff j = P.coeff j := by
  have h := congrArg (fun A : R[X] => A.coeff j) (modByMonic_add_div P (X^n))
  simpa only [coeff_add,coeff_X_pow_mul',ite_eq_right (not_le.mpr lt),add_zero] using h

section
variable [Field K] {red : R →+* K}
variable {L : (M g R)[X]} (mon : L.Monic)
    (cut : L.map (MvPolynomial.map red) = X^(2*g+2))

include mon cut

theorem reduced (P : (M g R)[X]) (b : Block g) :
    MvPolynomial.map red ((P %ₘ L).coeff (power b)) =
      (P.map (MvPolynomial.map red)).coeff (power b) := by
  rw [← coeff_map, map_modByMonic _ mon,cut,keep _ (power_lt b)]

theorem evaluated (x : All g → R) (P : (M g R)[X])
    (h : ∀ b : Block g, MvPolynomial.eval x ((P %ₘ L).coeff (power b)) = 0) :
    L.map (MvPolynomial.eval x) ∣ P.map (MvPolynomial.eval x) := by
  have nontriv : Nontrivial R := red.domain_nontrivial
  have degree : L.natDegree = 2*g+2 := by
    rw [← mon.natDegree_map (MvPolynomial.map red),cut,natDegree_X_pow]
  have diff : L ≠ 1 := by
    intro e
    rw [e,natDegree_one] at degree
    omega
  have deg := natDegree_modByMonic_lt P mon diff
  rw [degree] at deg
  rw [← modByMonic_eq_zero_iff_dvd (mon.map _), ← map_modByMonic _ mon]
  ext j
  rw [coeff_map,coeff_zero]
  by_cases hi : j < 2*g+2
  · obtain ⟨b,hb⟩ := powers.surjective (⟨j,hi⟩ : Fin (2*g+2))
    have hb' : power b = j := congrArg Fin.val hb
    exact hb' ▸ h b
  rw [coeff_eq_zero_of_natDegree_lt (deg.trans_le (le_of_not_gt hi)),map_zero]

end

variable [Field K] {π : R} [IsAdicComplete (Ideal.span {π}) R] {red : R →+* K}
    {α H d W : Fin g → K} {c : K}

/-- The remainders supply polynomial equations even when every L_i depends
on the coefficients being lifted. -/
theorem lift (surj : Function.Surjective red) (ker : ∀ x, red x = 0 ↔ π ∣ x)
    (inj : Function.Injective α) (nz : ∀ i, H i ≠ 0) (hc : c ≠ 0)
    (nd : ∀ i, d i ≠ 0)
    (L P Q : Fin g → (M g R)[X]) (mon : ∀ i, (L i).Monic)
    (cut : ∀ i, (L i).map (MvPolynomial.map red) = X^(2*g+2))
    (one : ∀ i, (P i).map (MvPolynomial.map red) = first d i)
    (two : ∀ i, (Q i).map (MvPolynomial.map red) = second α H c W i) :
    ∃ x : All g → R, (∀ s, red (x s) = start c d W s) ∧
      ∀ i, (L i).map (MvPolynomial.eval x) ∣ (P i).map (MvPolynomial.eval x) ∧
        (L i).map (MvPolynomial.eval x) ∣ (Q i).map (MvPolynomial.eval x) := by
  let form (B : Fin g → (M g R)[X]) (r : Index g) :=
    (B r.2 %ₘ L r.2).coeff (power r.1)
  let F : All g → M g R := Sum.elim (form P) (form Q)
  have aff : ∀ r, MvPolynomial.map red (F r) = affine α H c d W r := by
    rintro (⟨b,i⟩ | ⟨b,i⟩)
    · change MvPolynomial.map red ((P i %ₘ L i).coeff (power b)) = _
      rw [reduced (mon i) (cut i),one,first_coeff α H c d W]
    change MvPolynomial.map red ((Q i %ₘ L i).coeff (power b)) = _
    rw [reduced (mon i) (cut i),two,second_coeff α H c d W]
  obtain ⟨x,digits,zero⟩ := VariableOrbitProjectInterpolation.lift surj ker inj nz hc nd aff
  exact ⟨x,digits,fun i =>
    ⟨evaluated (mon i) (cut i) x (P i) (fun b => zero (.inl (b,i))),
      evaluated (mon i) (cut i) x (Q i) (fun b => zero (.inr (b,i)))⟩⟩

#print axioms keep
#print axioms reduced
#print axioms evaluated
#print axioms lift

end
end Proofs.Beal.VariableOrbitProjectRemainder
