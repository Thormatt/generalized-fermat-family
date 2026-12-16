module

public import Proofs.Beal.VariableOrbitProjectDigit
import Mathlib.Tactic

/-! # The leading digit under the projected Frobenius difference -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectFrob
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {R K : Type*} [CommRing R] [Field K] {red : R →+* K}
    {π t x y : R} {a b : K}

def First (red : R →+* K) (t x : R) (a : K) : Prop :=
  ∃ u, x=1+t*u ∧ red u=a

namespace First

theorem one (red : R →+* K) (t : R) : First red t 1 0 := ⟨0,by simp,map_zero _⟩

theorem mul (h : First red t x a) (k : First red t y b) (zero : red t=0) :
    First red t (x*y) (a+b) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := k
  exact ⟨u+v+t*u*v,by ring,by simp [zero]⟩

theorem square (h : First red t x a) (zero : red t=0) : First red t (x^2) (2*a) := by
  rw [sq,two_mul]
  exact h.mul h zero

theorem prod {I : Type*} (s : Finset I) {X : I → R} {A : I → K}
    (zero : red t=0) (h : ∀ i, First red t (X i) (A i)) :
    First red t (∏ i ∈ s, X i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one red t
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i).mul ih zero

theorem residue (h : First red t x a) (zero : red t=0) : red x=1 := by
  obtain ⟨u,rfl,_⟩ := h
  simp [zero]

theorem frobenius {q : ℕ} (h : First red t x a) {φ : R →+* R}
    (fix : φ t=t) (fro : ∀ u, red (φ u)=red u^q) : First red t (φ x) (a^q) := by
  obtain ⟨u,rfl,rfl⟩ := h
  exact ⟨φ u,by rw [map_add,map_one,map_mul,fix],fro u⟩

end First

theorem bracket (two : (2:K)≠0) {z w : K} (u : 1+z≠0) (v : 1+w≠0) (diff : z≠w) :
    (1-z)/(1+z) ≠ (1-w)/(1+w) := by
  intro eq
  have h := (div_eq_div_iff u v).mp eq
  apply mul_ne_zero two (sub_ne_zero.mpr diff)
  linear_combination -h

variable {q : ℕ} [hp : Fact q.Prime] [CharP K q]

theorem moved (two : (2:K)≠0) {z v : K} (uv : v≠0) (fv : v^q=v) (u : 1+z≠0)
    (diff : z^q≠z) : v*((1-z)/(1+z)) ≠ (v*((1-z)/(1+z)))^q := by
  have h : 1+z^q≠0 := by rw [←one_pow q,←add_pow_char]; exact pow_ne_zero _ u
  rw [mul_pow,fv,div_pow,sub_pow_char,add_pow_char,one_pow]
  exact fun eq => bracket two u h (Ne.symm diff) (mul_left_cancel₀ uv eq)

variable [IsDomain R] [IsIntegrallyClosed R] {L : Type*} [Field L]
    [Algebra R L] [IsFractionRing R L]
local notation "ι" => algebraMap R L

theorem distinguish (ker : ∀ u, red u=0 ↔ π ∣ u) (ram : π^(q-1) ∣ (q:R)) (nz : π≠0)
    (uy : IsUnit y) (h : First red (π^(q-1)) x a) (k : First red (π^(q-1)) y b)
    (diff : a≠b) : ¬ ∃ u : L, u^q=ι x/ι y := by
  have zero : red (π^(q-1))=0 := (ker _).mpr
    (dvd_pow_self _ (Nat.sub_pos_of_lt hp.out.one_lt).ne')
  have unit := k.residue zero
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact VariableOrbitProjectDigit.field ker ram nz (unit ▸ one_ne_zero) uy
    (a:=u-v) (by rw [hu,hv];ring) (by rw [map_sub];exact sub_ne_zero.mpr diff)

#print axioms moved
#print axioms distinguish

end
end Proofs.Beal.VariableOrbitProjectFrob
