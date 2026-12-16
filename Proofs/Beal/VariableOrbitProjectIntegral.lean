module

public import Proofs.Beal.VariableOrbitProjectSource
public import Proofs.Beal.VariableOrbitProjectSection
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-! # Integral interpolation and vanishing of its auxiliary section -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectIntegral
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableOrbitProjectVandermonde VariableOrbitProjectAffine
open VariableOrbitProjectSource
open VariableOrbitProjectSystem (row)
open VariableOrbitProjectSection (base linear)
variable {R K : Type*} [CommRing R] [Field K] {g s : ℕ}

private theorem degree_symbols (R : Type*) [CommRing R] (pos : 0<g) (b : Block g) :
    (symbols R b).natDegree < g := by
  apply Nat.lt_of_le_pred pos
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans
    (Nat.le_pred_of_lt j.isLt))

private theorem degree_Z (π : R) (α : Fin g → R) (i : Fin g) :
    (Z π α i).natDegree ≤ 2*g+1 := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans ?_))
  apply natDegree_sum_le_of_forall_le
  intro b _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans
    (Nat.le_of_lt_succ (power_lt b)))

private theorem eval_const (x : All g → R) (f : R[X]) :
    (f.map MvPolynomial.C).map (MvPolynomial.eval x) = f := by
  ext j
  rw [coeff_map,coeff_map,MvPolynomial.eval_C]

private theorem eval_U (x : All g → R) (i : Fin g) :
    MvPolynomial.eval x (U R i) = x (.inr (.inr (.inr ()),i)) :=
  MvPolynomial.eval_X _

private theorem eval_L (π : R) (s : ℕ) (W : Fin g → R) (i : Fin g) (x : All g → R) :
    (L π s W i).map (MvPolynomial.eval x) =
      (X-C (π^s*x (.inr (.inr (.inr ()),i))))^(2*g+1)*(X+C (π^(s+2*g)*W i)) := by
  simp only [L,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_add,
    map_X,map_C,_root_.map_mul,_root_.map_pow,MvPolynomial.eval_C,eval_U]

private theorem eval_Z {π : R} {red : R →+* K} (zero : red π = 0)
    (α : Fin g → R) (i : Fin g) (x : All g → R) :
    ((Z π α i).map (MvPolynomial.eval x)).map red = C (red (α i)) := by
  simp only [Z,Polynomial.map_add,Polynomial.map_mul,map_C,MvPolynomial.eval_C,zero,
    C_0,zero_mul,add_zero]

private theorem curve {f : R[X]} (π : R) (α : Fin g → R)
    (i : Fin g) (x : All g → R) (root : f.eval (α i) = 0) {B : R[X]}
    (dvd : B ∣ (P π α f i).map (MvPolynomial.eval x)) :
    B ∣ f.comp ((Z π α i).map (MvPolynomial.eval x)) - C π*X^2 := by
  have eq := congrArg (Polynomial.map (MvPolynomial.eval x)) (P_identity π α i root)
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,map_comp,
    eval_const,MvPolynomial.eval_C] at eq
  rw [eq]
  exact dvd_mul_of_dvd_right dvd _

variable {π c : R} {red : R →+* K} [IsAdicComplete (Ideal.span {π}) R]
  [hp : Fact (2*g+1).Prime] {α : Fin g → R} {G H : R[X]}

theorem solve (surj : Function.Surjective red) (ker : ∀ x, red x = 0 ↔ π ∣ x)
    (deep : 2 ≤ s) (ram : ((2*g+1:ℕ):R) = π^(2*g)*c) (unit : red c ≠ 0)
    (root : ∀ i, (G*H).eval (α i) = 0) (inj : Function.Injective (red ∘ α))
    (nz : ∀ i, red (H.eval (α i)) ≠ 0)
    (nd : ∀ i, red ((G*H).derivative.eval (α i)) ≠ 0) (W : Fin g → R) :
    ∃ (u : Fin g → R) (A B : Fin (g+1) → R[X]) (z : Fin g → R[X]),
      (∀ l, (A l).natDegree < g) ∧ (∀ l, (B l).natDegree < g) ∧
      B (Fin.last g) = 0 ∧ ∀ i,
        red (u i) = red (W i) / red c ∧ (z i).map red = C (red (α i)) ∧
        (z i).natDegree ≤ 2*g+1 ∧
        (X-C (π^s*u i))^(2*g+1)*(X+C (π^(s+2*g)*W i)) ∣
          (G*H).comp (z i) - C π * X^2 ∧
        (X-C (π^s*u i))^(2*g+1)*(X+C (π^(s+2*g)*W i)) ∣
          (base π (π^(s+2*g)) G A).comp (z i) + X*(linear π (π^(s+2*g)) G B).comp (z i) := by
  have pos : 0 < g := by have := hp.out.two_le; omega
  have zero := (ker π).mpr dvd_rfl
  obtain ⟨T,x,digits,eq,dvd⟩ :=
    VariableOrbitProjectSource.lift surj ker deep ram unit root inj nz nd W
  let φ := MvPolynomial.eval x
  let A := fun l => (even (g:=g) R l).map φ
  let B := fun l => (odd (g:=g) R l).map φ
  let z := fun i => (Z π α i).map φ
  refine ⟨fun i => x (.inr (.inr (.inr ()),i)),A,B,z,?_,?_,?_,?_⟩
  · intro l
    exact natDegree_map_le.trans_lt (degree_symbols R pos (.inl l))
  · intro l
    cases l using Fin.lastCases with
    | last => simpa [B] using pos
    | cast j =>
      unfold B
      rw [odd_cast]
      exact natDegree_map_le.trans_lt (degree_symbols R pos (.inr (.inl j)))
  · simp [B]
  intro i
  have hz := eval_Z zero α i x
  refine ⟨digits _,hz,natDegree_map_le.trans (degree_Z π α i),?_⟩
  rw [← eval_L π s W i x]
  have first : (L π s W i).map φ ∣ (G*H).comp (z i) - C π * X^2 :=
    curve π α i x (root i) (dvd i).1
  refine ⟨first,VariableOrbitProjectSection.vanish _ _ _ _ _ _ _ ((T i).map φ) _ first ?_ ?_ ?_⟩
  · have second := (dvd i).2
    simp only [Q,Polynomial.map_sub,map_row,map_comp,eval_const] at second
    exact second
  · have e := congrArg (Polynomial.map (MvPolynomial.eval x)) (eq i)
    simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      _root_.map_pow,MvPolynomial.eval_C] using e
  · rw [eval_L]
    exact VariableOrbitProjectSection.denominator surj ker hz
      (by rw [eval_map_apply]; exact nz i)

#print axioms solve

end
end Proofs.Beal.VariableOrbitProjectIntegral
