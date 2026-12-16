module

public import Proofs.Beal.VariableOrbitRayShiftDouble
import Mathlib.Tactic

/-! # Real transitivity for branch shifts

If powers of q up to sign cover the nonzero exponents modulo p,
the visibility of any branch is independent of the primitive root.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftOrbit
open VariableWitt VariableCharacter VariableCusp VariableSplitWitt
open VariableOrbitRayShiftDigit VariableOrbitRayShiftDouble
set_option maxHeartbeats 1200000

def Full (p q : ℕ) : Prop :=
  ∀ j, 0<j → j<p → ∃ n : ℕ, q^n%p=j ∨ q^n%p=p-j

def check (p q : ℕ) : Bool :=
  (List.range p).all (fun j => j == 0 || (List.range p).any
    (fun n => q^n%p == j || q^n%p == p-j))

theorem full_of_check {p q : ℕ} (h : check p q = true) : Full p q := by
  intro j pos lt
  have a := List.all_eq_true.mp h j (List.mem_range.mpr lt)
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at a
  obtain ⟨n,_,hn⟩ := a.resolve_left pos.ne'
  exact ⟨n,hn⟩

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharP K q] [Finite K] {w : K}
    (h : VariableAwayFields.Range p q) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (br : Branch)

omit [CharP K q] [Finite K] hp hq in
include hw in
theorem covers (full : Full p q) {j : ℕ} (pos : 0<j) (lt : j<p) :
    ∃ n : ℕ, w^(q^n)=w^j ∨ w^(q^n)=(w^j)⁻¹ := by
  obtain ⟨n,e⟩ := full j pos lt
  refine ⟨n,?_⟩
  rw [pow_eq_pow_mod _ hw.pow_eq_one]
  rcases e with e | e
  · exact Or.inl (by rw [e])
  · right
    apply eq_inv_of_mul_eq_one_left
    rw [e,←pow_add,Nat.sub_add_cancel lt.le,hw.pow_eq_one]

theorem inversion : shift q (ρ q K (disk h br odd hw.inv).E) =
    shift q (ρ q K (disk h br odd hw).E) := by
  have h2 := hw.pow_of_coprime 2
    ((Nat.coprime_primes Nat.prime_two hp.out).mpr h.odd.ne)
  by_cases e : br=.axis
  · subst br
    rw [axis,axis,inv_pow,d_inv odd h2,d_inv odd hw]
  · rw [infinity h odd hw.inv br e,infinity h odd hw br e,
      inv_pow,d_inv odd h2,d_inv odd hw]

theorem visible (full : Full p q) (yes : Shift h br odd hw) {v : K}
    (hv : IsPrimitiveRoot v p) : Shift h br odd hv := by
  obtain ⟨j,lt,eq⟩ := hw.eq_pow_of_pow_eq_one hv.pow_eq_one
  have pos : 0<j := by
    by_contra! le
    rw [show j=0 by omega,pow_zero] at eq
    exact hv.ne_one hp.out.one_lt eq.symm
  obtain ⟨n,e⟩ := covers hw full pos lt
  rw [eq] at e
  have ok := Shift.map h br odd hw yes (iterateFrobenius K q n)
  let u := iterateFrobenius K q n w
  have pass : ∀ x:K, ∀ hx:IsPrimitiveRoot x p, u=x → Shift h br odd hx := by
    intro x hx ex
    subst x
    exact ok
  rcases e with e|e
  · exact pass v hv e
  · have g := pass v⁻¹ hv.inv e
    rw [Shift,inversion] at g
    exact g

theorem invisible (full : Full p q) (no : ¬Shift h br odd hw) {v : K}
    (hv : IsPrimitiveRoot v p) :
    shift q (ρ q K (disk h br odd hv).E) = 0 := by
  by_contra yes
  exact no (visible h odd hv br full yes hw)

#print axioms full_of_check
#print axioms covers
#print axioms visible
#print axioms invisible
end Proofs.Beal.VariableOrbitRayShiftOrbit
