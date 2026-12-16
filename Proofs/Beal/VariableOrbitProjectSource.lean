module

public import Proofs.Beal.VariableOrbitProjectRemainder
public import Proofs.Beal.VariableOrbitProjectModulus
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! # Constructing the polynomial equations before residue reduction -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectSource
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableOrbitProjectVandermonde VariableOrbitProjectAffine
open VariableOrbitProjectSystem (row)
variable {R K : Type*} [CommRing R] [Field K] {g s : ℕ}

/-- Removing a chosen linear factor avoids division by π in the
polynomial formulation of the first equation. -/
def slope (f : R[X]) (a : R) := f /ₘ (X-C a)

theorem factor {f : R[X]} {a : R} (h : f.eval a = 0) :
    f = (X-C a)*slope f a := by
  have e := modByMonic_add_div f (X-C a)
  rw [modByMonic_X_sub_C_eq_C_eval f a,h,C_0,zero_add] at e
  exact e.symm

theorem slope_eval {f : R[X]} {a : R} (h : f.eval a = 0) :
    (slope f a).eval a = f.derivative.eval a := by
  conv_rhs => rw [factor h]
  simp [derivative_mul]

def Z (π : R) (α : Fin g → R) (i : Fin g) : (M g R)[X] :=
  C (MvPolynomial.C (α i)) + C (MvPolynomial.C π)*E R i

def P (π : R) (α : Fin g → R) (f : R[X]) (i : Fin g) : (M g R)[X] :=
  E R i * (((slope f (α i)).map MvPolynomial.C).comp (Z π α i)) - X^2

def Q (π : R) (α : Fin g → R) (H : R[X]) (T : Fin g → (M g R)[X]) (i : Fin g) :
    (M g R)[X] :=
  row X ((H.map MvPolynomial.C).comp (Z π α i))
    (fun l => (even R l).comp (Z π α i)) (fun l => (odd R l).comp (Z π α i)) - T i

def L (π : R) (s : ℕ) (W : Fin g → R) (i : Fin g) : (M g R)[X] :=
  (X-C ((MvPolynomial.C π)^s*U R i))^(2*g+1) *
    (X+C ((MvPolynomial.C π)^(s+2*g)*MvPolynomial.C (W i)))

theorem L_monic (π : R) (s : ℕ) (W : Fin g → R) (i : Fin g) :
    (L π s W i).Monic :=
  ((monic_X_sub_C _).pow _).mul (monic_X_add_C _)

theorem P_identity (π : R) (α : Fin g → R) {f : R[X]} (i : Fin g) (h : f.eval (α i) = 0) :
    (f.map MvPolynomial.C).comp (Z π α i) - C (MvPolynomial.C π)*X^2 =
      C (MvPolynomial.C π)*P π α f i := by
  conv_lhs => rw [factor h]
  rw [Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,mul_comp,sub_comp,X_comp,C_comp]
  unfold P Z
  ring

theorem map_row (A B : Fin (g+1) → R[X]) (J : R[X]) {S : Type*} [CommRing S] (φ : R →+* S) :
    (row X J A B).map φ = row X (J.map φ)
      (fun l => (A l).map φ) (fun l => (B l).map φ) := by
  simp only [row,Polynomial.map_sum,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X]

theorem map_symbols (red : R →+* K) (b : Block g) :
    (symbols R b).map (MvPolynomial.map red) = symbols K b := by
  simp only [symbols,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
    MvPolynomial.map_X]

theorem map_E (red : R →+* K) (i : Fin g) :
    (E R i).map (MvPolynomial.map red) = E K i := by
  simp only [E,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
    MvPolynomial.map_X]

theorem map_odd (red : R →+* K) (l : Fin (g+1)) :
    (odd R l).map (MvPolynomial.map red) = odd K l := by
  cases l using Fin.lastCases with
  | last => simp
  | cast j => rw [odd_cast, odd_cast,map_symbols]

variable {π c : R} {red : R →+* K}

theorem map_L (deep : 2 ≤ s) (zero : red π = 0) (W : Fin g → R) (i : Fin g) :
    (L π s W i).map (MvPolynomial.map red) = X^(2*g+2) := by
  simp only [L,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_add,
    map_C,map_X,map_mul,map_pow,MvPolynomial.map_C,zero,MvPolynomial.C_0,zero_pow (by omega : s≠0),
    zero_pow (by omega : s+2*g≠0),zero_mul,C_0,sub_zero,add_zero,pow_succ]

theorem map_Z (zero : red π = 0) (α : Fin g → R) (i : Fin g) :
    (Z π α i).map (MvPolynomial.map red) = C (MvPolynomial.C (red (α i))) := by
  simp only [Z,Polynomial.map_add,Polynomial.map_mul,map_C,MvPolynomial.map_C,zero,
    MvPolynomial.C_0,C_0,zero_mul,add_zero]

theorem reduce_comp (zero : red π = 0) (α : Fin g → R) (i : Fin g) (H : R[X]) :
    ((H.map MvPolynomial.C).comp (Z π α i)).map (MvPolynomial.map red) =
      C (MvPolynomial.C (red (H.eval (α i)))) := by
  rw [map_comp,map_Z zero,comp_C]
  have e : (MvPolynomial.C (red (α i)) : M g K) =
      MvPolynomial.map red (MvPolynomial.C (α i)) := (MvPolynomial.map_C _ _).symm
  rw [e,eval_map_apply,eval_map_apply,MvPolynomial.map_C]

theorem reduce_P (zero : red π = 0) (α : Fin g → R) {f : R[X]}
    (root : ∀ i, f.eval (α i) = 0) (i : Fin g) :
    (P π α f i).map (MvPolynomial.map red) =
      first (fun j => red (f.derivative.eval (α j))) i := by
  rw [P, Polynomial.map_sub,Polynomial.map_mul,map_E,reduce_comp zero,slope_eval (root i),
    Polynomial.map_pow,map_X,mul_comm]
  rfl

theorem reduce_Q (zero : red π = 0) (α : Fin g → R) (H : R[X])
    (W : Fin g → R) (T : Fin g → (M g R)[X])
    (corr : ∀ i, (T i).map (MvPolynomial.map red) =
      C (MvPolynomial.C (red (W i)) - MvPolynomial.C (red c) * U K i)*X^(2*g+1))
    (i : Fin g) :
    (Q π α H T i).map (MvPolynomial.map red) =
      second (red ∘ α) (fun j => red (H.eval (α j))) (red c) (red ∘ W) i := by
  rw [Q,Polynomial.map_sub,map_row,reduce_comp zero,corr]
  simp only [map_comp,map_Z zero,even,map_symbols,map_odd,comp_C,second,Function.comp_apply]

theorem scaled [Fact (2*g+1).Prime] (deep : 2 ≤ s)
    (ram : ((2*g+1:ℕ):R) = π^(2*g)*c) (zero : red π = 0)
    (W : Fin g → R) :
    ∃ T : Fin g → (M g R)[X],
      (∀ i, L π s W i = X^(2*g+2)+C ((MvPolynomial.C π)^(s+2*g))*T i) ∧
      ∀ i, (T i).map (MvPolynomial.map red) =
        C (MvPolynomial.C (red (W i)) - MvPolynomial.C (red c) * U K i)*X^(2*g+1) := by
  have hr : ((2*g+1:ℕ):M g R) = (MvPolynomial.C π)^(2*g+1-1)*MvPolynomial.C c := by
    simpa only [Nat.add_sub_cancel,_root_.map_natCast,_root_.map_mul,_root_.map_pow] using
      congrArg (MvPolynomial.C : R →+* M g R) ram
  choose T eq dvd using fun i =>
    VariableOrbitProjectModulus.polynomial deep hr (U R i) (MvPolynomial.C (W i))
  refine ⟨T,?_,?_⟩
  · simpa only [Nat.add_sub_cancel,L] using eq
  intro i
  obtain ⟨D,h⟩ := dvd i
  have e := congrArg (Polynomial.map (MvPolynomial.map red)) h
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,
    _root_.map_sub,_root_.map_mul,MvPolynomial.map_C,U,MvPolynomial.map_X,zero,MvPolynomial.C_0,C_0,zero_mul,
    sub_eq_zero] at e
  simpa only [U,_root_.map_sub,_root_.map_mul] using e

theorem lift [IsAdicComplete (Ideal.span {π}) R] [Fact (2*g+1).Prime]
    (surj : Function.Surjective red) (ker : ∀ x, red x = 0 ↔ π ∣ x)
    (deep : 2 ≤ s) (ram : ((2*g+1:ℕ):R) = π^(2*g)*c) (unit : red c ≠ 0)
    {α : Fin g → R} {f H : R[X]} (root : ∀ i, f.eval (α i) = 0)
    (inj : Function.Injective (red ∘ α))
    (nz : ∀ i, red (H.eval (α i)) ≠ 0)
    (nd : ∀ i, red (f.derivative.eval (α i)) ≠ 0)
    (W : Fin g → R) :
    ∃ (T : Fin g → (M g R)[X]) (x : All g → R),
      (∀ j, red (x j) = start (red c) (fun i => red (f.derivative.eval (α i))) (red ∘ W) j) ∧
      (∀ i, L π s W i = X^(2*g+2)+C ((MvPolynomial.C π)^(s+2*g))*T i) ∧
      ∀ i, (L π s W i).map (MvPolynomial.eval x) ∣ (P π α f i).map (MvPolynomial.eval x) ∧
        (L π s W i).map (MvPolynomial.eval x) ∣ (Q π α H T i).map (MvPolynomial.eval x) := by
  have zero := (ker π).mpr dvd_rfl
  obtain ⟨T,eq,corr⟩ := scaled deep ram zero W
  obtain ⟨x,digits,h⟩ := VariableOrbitProjectRemainder.lift surj ker inj nz unit nd
    (L π s W) (P π α f) (Q π α H T) (L_monic π s W) (map_L deep zero W)
    (reduce_P zero α root) (reduce_Q zero α H W T corr)
  exact ⟨T,x,digits,eq,h⟩

#print axioms factor
#print axioms slope_eval
#print axioms L_monic
#print axioms P_identity
#print axioms map_row
#print axioms map_symbols
#print axioms map_E
#print axioms map_odd
#print axioms map_L
#print axioms map_Z
#print axioms reduce_comp
#print axioms reduce_P
#print axioms reduce_Q
#print axioms scaled
#print axioms lift

end
end Proofs.Beal.VariableOrbitProjectSource
