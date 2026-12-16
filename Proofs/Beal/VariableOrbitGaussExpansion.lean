module

public import Proofs.Beal.VariableOrbitGaussLeading
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic

/-! # The leading Gauss congruence in a ramified ring

In the quotient by P^(q−1) the character values are fixed by Frobenius.
Consequently each binomial coefficient sum is fixed too. If it is zero
modulo P, its q-th power vanishes in the thicker quotient.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussExpansion
open Finset VariableOrbitGaussLeading
noncomputable section
set_option maxHeartbeats 750000

variable {R : Type*} [CommRing R] {q k : ℕ} [hq : Fact q.Prime]
    {c : (ZMod q)ˣ → R} {ξ : R}

def G (q : ℕ) [Fact q.Prime] (c : (ZMod q)ˣ → R) (ξ : R) : R :=
  ∑ x : (ZMod q)ˣ, c x * ξ^(x:ZMod q).val

omit hq in
theorem binomial (ξ : R) (n : ℕ) (hn : n<q) :
    ξ^n=∑ j ∈ range q, (n.choose j:R)*(ξ-1)^j := by
  have eq := add_pow (ξ-1) (1:R) n
  rw [sub_add_cancel] at eq
  rw [eq,← sum_subset (range_mono hn) (f:=fun j => (n.choose j:R)*(ξ-1)^j)
    (by
      intro j _ out
      rw [Nat.choose_eq_zero_of_lt (by have h := mt mem_range.mpr out; omega),
        Nat.cast_zero,zero_mul])]
  exact sum_congr rfl fun j _ => by simp [mul_comm]

theorem expansion (c : (ZMod q)ˣ → R) (ξ : R) :
    G q c ξ=∑ j ∈ range q, coeff q c j * (ξ-1)^j := by
  simp only [G,fun x : ZMod q => binomial ξ _ x.val_lt,coeff,mul_sum,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc]

theorem deep (P : Ideal R) (ne : P ≠ ⊤) (ram : (q:R) ∈ P^(q-1))
    (fixed : ∀ x, (c x)^q=c x) {j : ℕ}
    (low : coeff q c j ∈ P) : coeff q c j ∈ P^(q-1) := by
  let I := P^(q-1)
  have neI : I ≠ ⊤ := fun e => ne (top_unique
    (e ▸ (show I ≤ P from Ideal.pow_le_self (by have := hq.out.one_lt;omega))))
  let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr neI
  let f := Ideal.Quotient.mk I
  have : CharP (R ⧸ I) q := (CharP.charP_iff_prime_eq_zero hq.out).mpr (by
    rw [← map_natCast f,Ideal.Quotient.eq_zero_iff_mem]
    exact ram)
  have stable : frobenius (R ⧸ I) q (f (coeff q c j))=f (coeff q c j) := by
    simp only [coeff,map_sum,map_mul,map_natCast]
    refine sum_congr rfl fun x _ => ?_
    rw [frobenius_def,←map_pow,fixed]
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change f (coeff q c j)=0
  rw [←stable,frobenius_def,←map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_le_pow_right (Nat.sub_le q 1) (Ideal.pow_mem_pow low q)

theorem initial (P : Ideal R) (φ : R →+* ZMod q) (ker : ∀ x, x ∈ P ↔ φ x=0)
    (ram : (q:R) ∈ P^(q-1)) (small : ξ-1∈P)
    (fixed : ∀ x, (c x)^q=c x)
    (residue : ∀ x : (ZMod q)ˣ, φ (c x) * (x:ZMod q)^k=1) (hk : k<q-1) :
    G q c ξ - coeff q c k * (ξ-1)^k ∈ P^(k+1) := by
  have ne : P ≠ ⊤ := by
    intro e
    exact one_ne_zero ((map_one φ).symm.trans ((ker _).mp (by rw [e]; exact Submodule.mem_top)))
  rw [expansion,← sum_erase_eq_sub (mem_range.mpr (by omega : k<q))]
  refine Ideal.sum_mem _ fun j hj => ?_
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h|h
  · apply Ideal.mul_mem_right
    exact Ideal.pow_le_pow_right hk (deep P ne ram fixed ((ker _).mpr (vanish φ residue h hk)))
  · exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right h (Ideal.pow_mem_pow small j))

#print axioms expansion
#print axioms deep
#print axioms initial
end
end Proofs.Beal.VariableOrbitGaussExpansion
