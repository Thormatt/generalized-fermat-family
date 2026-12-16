module

public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Nat.Defs

/-! # Divisibility and endpoint filtrations

A global class may have a local root of order q^i. Its reduction belongs
to F i. Reading the local root gives a value in W i. The step lemma
compares two such readings when the global reductions agree modulo
the next divisibility layer.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankFiltration

variable {G L C A : Type*} [CommGroup G] [CommGroup L] [CommGroup C] [CommGroup A]
    (q : ℕ) (loc : G →* L) (red : G →* C) (ψ : L →* A)

/-- Global residues whose lifts can be divided locally to depth i. -/
def F (i : ℕ) : Subgroup C where
  carrier := {c | ∃ (x : G) (y : L), red x = c ∧ loc x = y^(q^i)}
  one_mem' := ⟨1,1,map_one _,by rw [map_one,one_pow]⟩
  mul_mem' := by
    rintro _ _ ⟨x,y,rfl,h⟩ ⟨x',y',rfl,h'⟩
    exact ⟨x*x',y*y',map_mul ..,by rw [map_mul,h,h',mul_pow]⟩
  inv_mem' := by
    rintro _ ⟨x,y,rfl,h⟩
    exact ⟨x⁻¹,y⁻¹,map_inv ..,by rw [map_inv,h,inv_pow]⟩

/-- Readings of local roots of global classes at depth i. -/
def W (i : ℕ) : Subgroup A where
  carrier := {w | ∃ (x : G) (y : L), ψ y = w ∧ loc x = y^(q^i)}
  one_mem' := ⟨1,1,map_one _,by rw [map_one,one_pow]⟩
  mul_mem' := by
    rintro _ _ ⟨x,y,rfl,h⟩ ⟨x',y',rfl,h'⟩
    exact ⟨x*x',y*y',map_mul ..,by rw [map_mul,h,h',mul_pow]⟩
  inv_mem' := by
    rintro _ ⟨x,y,rfl,h⟩
    exact ⟨x⁻¹,y⁻¹,map_inv ..,by rw [map_inv,h,inv_pow]⟩

theorem down (i : ℕ) : F q loc red (i+1) ≤ F q loc red i := by
  rintro _ ⟨x,y,rfl,h⟩
  exact ⟨x,y^q,rfl,by rw [h,pow_succ',pow_mul]⟩

theorem up (i : ℕ) : W q loc ψ i ≤ W q loc ψ (i+1) := by
  rintro _ ⟨x,y,rfl,h⟩
  exact ⟨x^q,y,rfl,by rw [map_pow,h,pow_succ,pow_mul]⟩

theorem start (zero : ∀ x, ψ (loc x) = 1) (w : W q loc ψ 0) : w=1 := by
  obtain ⟨x,y,e,h⟩ := w.property
  rw [pow_zero,pow_one] at h
  exact Subtype.ext (e.symm.trans (h ▸ zero x : ψ y = 1))

variable {q loc red ψ}

/-- Dividing a difference by q produces an earlier reading. This only
requires that every element of the reduction kernel have a q-th root. -/
theorem step (inj : Function.Injective (fun y : L => y^q))
    (ker : ∀ x, red x=1 → ∃ z, x=z^q) (ann : ∀ y, ψ y ^ q=1)
    {i : ℕ} {x x' : G} {y y' : L}
    (h : loc x=y^(q^(i+1))) (h' : loc x'=y'^(q^(i+1)))
    (deep : red x / red x' ∈ F q loc red (i+2)) : ψ y / ψ y' ∈ W q loc ψ i := by
  obtain ⟨a,b,e,f⟩ := deep
  obtain ⟨z,hz⟩ := ker (x / x' / a) (by rw [map_div,map_div,e,div_self'])
  refine ⟨z,y / y' / b^q,by rw [map_div,map_div,map_pow,ann,div_one],?_⟩
  apply inj
  change loc z ^ q = ((y / y' / b^q)^(q^i))^q
  rw [←map_pow,←hz,map_div,map_div,h,h',f,←pow_mul,←pow_succ,div_pow,div_pow,
    ←pow_mul,←pow_succ']

#print axioms down
#print axioms up
#print axioms step

end Proofs.Beal.VariableOrbitRankFiltration
