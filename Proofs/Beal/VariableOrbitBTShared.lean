module

public import Proofs.Beal.VariableOrbitBTPhi
public import Proofs.Beal.VariableOrbitMassSquares
import Mathlib.Tactic

/-! # Loss from prime factors shared with a shifted integer -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBTShared
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open Finset

open VariableOrbitBTPhi

theorem multiples {X r : ℕ} {Q : Finset ℕ} (sub : Q ⊆ Icc 2 X) (pos : 0<r) :
    (#{q ∈ Q | r ∣ q-1}:ℝ) ≤ (X:ℝ)/r := by
  refine le_trans ?_ (VariableOrbitMassSquares.multiples X pos)
  norm_cast
  refine card_le_card_of_injOn (fun q => q-1) (fun q hq => ?_) ?_
  · obtain ⟨mem,dv⟩ := mem_filter.mp hq
    obtain ⟨lo,hi⟩ := mem_Icc.mp (sub mem)
    dsimp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,dv⟩
  intro a ha b hb eq
  have la := (mem_Icc.mp (sub (mem_filter.mp ha).1)).1
  have lb := (mem_Icc.mp (sub (mem_filter.mp hb).1)).1
  dsimp at eq
  omega

theorem bound {d v X L T : ℕ} {Q : Finset ℕ} {C : ℝ}
    (pos : 0<d) (cd : d.divisors.card ≤ v)
    (rough : ∀ r ∈ d.primeFactors, L<r)
    (sub : Q ⊆ Icc 2 X) (pt : 0<T) (nn : 0≤C)
    (small : ∀ r : ℕ, r.Prime → L<r → r≤T →
      (r:ℝ)*#{q ∈ Q | r ∣ q-1} ≤ C*Q.card) :
    (#{q ∈ Q | ¬d.Coprime (q-1)}:ℝ) ≤ C*Q.card*cost d + (v:ℝ)*X/T := by
  let B (r : ℕ) := Q.filter fun q => r ∣ q-1
  have cover : {q ∈ Q | ¬d.Coprime (q-1)} ⊆ d.primeFactors.biUnion B := by
    intro q hq
    obtain ⟨mem,bad⟩ := mem_filter.mp hq
    obtain ⟨r,pr,dv,dr⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact mem_biUnion.mpr ⟨r,Nat.mem_primeFactors.mpr ⟨pr,dv,pos.ne'⟩,mem_filter.mpr ⟨mem,dr⟩⟩
  have indiv (r : ℕ) (hr : r ∈ d.primeFactors) :
      ((B r).card:ℝ) ≤ C*Q.card*(r:ℝ)⁻¹ + (X:ℝ)/T := by
    have pr := Nat.prime_of_mem_primeFactors hr
    by_cases le : r≤T
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [←div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast pr.pos : (0:ℝ)<r),mul_comm]
      exact small r pr (rough r hr) le
    · refine le_add_of_nonneg_of_le (by positivity) ((multiples sub pr.pos).trans ?_)
      gcongr
      omega
  have size : d.primeFactors.card ≤ v := by
    rw [Nat.primeFactors_eq_to_filter_divisors_prime]
    exact (card_filter_le _ _).trans cd
  refine le_trans (by exact_mod_cast card_le_card cover)
    ((VariableOrbitMassSquares.unite _ _ indiv).trans ?_)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,←mul_div_assoc]
  exact add_le_add le_rfl (by gcongr)

#print axioms multiples
#print axioms bound

end
end Proofs.Beal.VariableOrbitBTShared
