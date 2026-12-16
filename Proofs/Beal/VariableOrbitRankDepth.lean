module

public import Proofs.Beal.VariableOrbitProjectDepth
import Mathlib.Tactic

/-! # Exact positive depth and two nonzero factors in the residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankDepth
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

variable {q : ℕ} [hq : Fact q.Prime] {a b : ℤ}

theorem exact_depth (depth : (q:ℤ)^2 ∣ a+b) (nz : a+b≠0) :
    ∃ (m : ℕ) (n : ℤ), 1≤m ∧ a+b=(q:ℤ)^(m+1)*n ∧ ¬ (q:ℤ) ∣ n := by
  obtain ⟨w,hw⟩ := depth
  have nw : w≠0 := fun e => nz (by rw [hw,e,mul_zero])
  have pr := Nat.prime_iff_prime_int.mp hq.out
  obtain ⟨n,hn,nd⟩ := (pr.finiteMultiplicity_iff_ne_zero.mpr nw).exists_eq_pow_mul_and_not_dvd
  refine ⟨1+multiplicity (q:ℤ) w,n,by omega,?_,nd⟩
  rw [show 1+multiplicity (q:ℤ) w+1=2+multiplicity (q:ℤ) w by omega,
    pow_add,mul_assoc,←hn,hw]

theorem extract (K : Type*) [Field K] [CharP K q] (big : 2<q)
    (ab : IsCoprime a b) (depth : (q:ℤ)^2 ∣ a+b) (nz : a+b≠0) :
    ∃ (m : ℕ) (n : ℤ), 1≤m ∧ a+b=(q:ℤ)^(m+1)*n ∧ (a:K)-b≠0 ∧ (n:K)≠0 := by
  obtain ⟨m,n,lo,e,nd⟩ := exact_depth depth nz
  have d := VariableOrbitProjectDepth.sum_unit big ab.neg_right (by rw [sub_neg_eq_add]; exact depth)
  rw [← sub_eq_add_neg] at d
  exact ⟨m,n,lo,e,by rw [← Int.cast_sub]; exact (CharP.intCast_eq_zero_iff K q _).not.mpr d,
    (CharP.intCast_eq_zero_iff K q _).not.mpr nd⟩

#print axioms exact_depth
#print axioms extract

end
end Proofs.Beal.VariableOrbitRankDepth
