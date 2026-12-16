module

public import Proofs.Beal.VariableOrbitBridgeDeterminant
public import Proofs.Beal.VariableOrbitBernoulliNumerator
public import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic

/-! # Counting right primes lost at a single odd moment -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeLoss
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableOrbitReverseResultant (factor reduce nonzero)
open VariableOrbitBernoulliNumerator (primitive)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitProgressionConvolution (M)
variable {p : ℕ}

/-- An upper bound for the number of distinct large prime divisors. -/
theorem count (S : Finset ℕ) {z : ℤ} {r : ℕ} (large : 1<p) (nz : z ≠ 0)
    (bound : z.natAbs ≤ p^r)
    (good : ∀ q ∈ S, q.Prime ∧ p < q ∧ (q:ℤ) ∣ z) : S.card ≤ r := by
  have dvd : (∏ q ∈ S, q) ∣ z.natAbs := by
    apply Finset.prod_primes_dvd _ (fun q h => (good q h).1.prime)
    intro q h
    exact (Int.natCast_dvd.mp (good q h).2.2)
  apply (Nat.pow_le_pow_iff_right large).mp
  calc
    p^S.card = ∏ _q ∈ S, p := by simp
    _ ≤ ∏ q ∈ S, q := Finset.prod_le_prod (fun q h => (good q h).2.1.le)
    _ ≤ _ := (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dvd).trans bound

def Bad (p n : ℕ) [Fact p.Prime] (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q => ∃ _ : Fact q.Prime, ¬ row p q n ∣ M p q

/-- This includes primes q ≤ n, with no denominator assumptions on them. -/
theorem loss (n : ℕ) (odd : Odd n) : ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime], 2 < p →
    ∀ S : Finset ℕ, (∀ q ∈ S, p < q) → (Bad p n S).card ≤ C*p := by
  obtain ⟨c,height⟩ := VariableOrbitBridgeDeterminant.height n
  refine ⟨n+1+c,fun p _ large S order => ?_⟩
  let g := (primitive p).choose
  have gen : orderOf g=p-1 := (primitive p).choose_spec
  let A := (Bad p n S).filter fun q => n < q
  have size : A.card ≤ c*p := by
    apply count A (by omega : 1<p) (Rat.num_ne_zero.mpr (nonzero large gen odd)) (height p large g)
    intro q h
    obtain ⟨mem,lt⟩ := mem_filter.mp h
    obtain ⟨mem,inst,bad⟩ := mem_filter.mp mem
    have l := order q mem
    refine ⟨inst.out,l,?_⟩
    by_contra cop
    apply bad
    rw [VariableOrbitBernoulliOdd.criterion large (inst.out.odd_of_ne_two (by omega)) gen,
      isCoprime_comm]
    exact (reduce large l.ne odd lt).mp cop
  have sub : Bad p n S ⊆ range (n+1) ∪ A := by
    intro q hq
    exact mem_union.mpr (by
      by_cases lt : n < q
      · exact .inr (mem_filter.mpr ⟨hq,lt⟩)
      exact .inl (mem_range.mpr (by omega)))
  rw [Nat.add_mul]
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ size))
  rw [card_range]
  exact Nat.le_mul_of_pos_right _ (by omega)

#print axioms count
#print axioms loss

end
end Proofs.Beal.VariableOrbitBridgeLoss
