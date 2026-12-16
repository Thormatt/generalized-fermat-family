module

public import Proofs.Beal.VariableOrbitProjectStep
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Tactic

/-! # A lifting theorem for the scaled interpolation equations

For the intended application R is the ring of integers of the local
cyclotomic field and π is one minus the primitive root. Only completeness
and separatedness for the principal ideal, and a surjective residue
map with that kernel, enter the lifting argument.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectLift
open MvPolynomial Submodule
noncomputable section

variable {I J R k : Type*} [CommRing R] [CommRing k] {π : R}

private theorem smod (n : ℕ) (x y : R) :
    x ≡ y [SMOD ((Ideal.span {π})^n • ⊤ : Submodule R R)] ↔ π^n ∣ x-y := by
  rw [SModEq.sub_mem]
  change x-y ∈ (Ideal.span {π})^n * ⊤ ↔ _
  rw [Ideal.mul_top,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

theorem limit [IsPrecomplete (Ideal.span {π}) R] {f : ℕ → R}
    (h : ∀ n, π^(n+1) ∣ f (n+1) - f n) :
    ∃ x : R, ∀ n, π^(n+1) ∣ x - f n := by
  let u (n : ℕ) := f (n-1)
  have c : AdicCompletion.IsAdicCauchy (Ideal.span {π}) R u := by
    rw [AdicCompletion.isAdicCauchy_iff]
    intro n
    apply SModEq.symm
    rw [smod]
    cases n with
    | zero => simp
    | succ i => exact h i
  obtain ⟨x,hx⟩ := IsPrecomplete.prec' u c
  exact ⟨x,fun n => (smod (n+1) x (f n)).mp (hx (n+1)).symm⟩

theorem zero [IsHausdorff (Ideal.span {π}) R] {x : R}
    (h : ∀ n : ℕ, π^(n+1) ∣ x) : x = 0 := by
  apply IsHausdorff.haus' (I := Ideal.span {π})
  intro n
  rw [smod,sub_zero]
  exact (pow_dvd_pow _ (Nat.le_succ n)).trans (h n)

variable [Fintype I] [IsAdicComplete (Ideal.span {π}) R]
    {red : R →+* k} (surj : Function.Surjective red)
    (ker : ∀ x, red x = 0 ↔ π ∣ x)
    {F : J → MvPolynomial I R} {b : J → k} {A : J → I → k}
    (aff : ∀ j, map red (F j) = C (b j) + ∑ i, C (A j i) * X i)
    (onto : Function.Surjective (fun u : I → k => fun j => ∑ i, A j i * u i))

include surj ker aff onto

/-- Any prescribed residue solution lifts, preserving every coordinate. -/
theorem lift (v : I → k) (sol : ∀ j, eval v (map red (F j)) = 0) :
    ∃ x : I → R, (∀ i, red (x i) = v i) ∧ ∀ j, eval x (F j) = 0 := by
  choose w hw using fun i => surj (v i)
  have res : red ∘ w = v := funext hw
  have init (j : J) : π ∣ eval w (F j) := by
    rw [← ker,eval₂_comp,res,← eval_map,sol]
  obtain ⟨f,first,step,approx⟩ := VariableOrbitProjectStep.sequence surj ker aff onto init
  choose x hx using fun i => limit (f := fun n => f n i) (fun n => step n i)
  refine ⟨x,?_,?_⟩
  · intro i
    have h := hx i 0
    rw [first,pow_one,← ker,map_sub,hw,sub_eq_zero] at h
    exact h
  intro j
  apply zero (π := π)
  intro n
  have div := VariableOrbitProjectIncrement.increment (F j) (x := f n) (y := x)
    (d := π^(n+1)) (fun i => hx i n)
  exact (dvd_sub_left (approx n j)).mp div

theorem exists_zero : ∃ x : I → R, ∀ j, eval x (F j) = 0 := by
  obtain ⟨v,hv⟩ := onto (fun j => -b j)
  have sol (j : J) : eval v (map red (F j)) = 0 := by
    have h : ∑ i, A j i * v i = -b j := congrFun hv j
    simp only [aff,map_add,map_mul,map_sum,eval_C,eval_X,h,add_neg_cancel]
  obtain ⟨x,_,hx⟩ := lift surj ker aff onto v sol
  exact ⟨x,hx⟩

#print axioms limit
#print axioms zero
#print axioms lift
#print axioms exists_zero
end
end Proofs.Beal.VariableOrbitProjectLift
