module

public import Proofs.Beal.VariableOrbitQuotientBlock
import Mathlib.Tactic

/-! # Normalize the sign even on the fixed tame component -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFixedNormalize
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitTameNormalize

variable {G F : Type*} [CommGroup G] [CommGroup F]
  {q : ℕ} (P : Subgroup G) (J τ : G →* G)

/-- Square and divide by the sign term. This costs only the branch
generator in addition to the allowed local subgroup. -/
theorem signed {x d : G} {t n : ℤ} (px : x∈P) (pj : J x∈P)
    (sign : x*J x=d^t) (jd : J d=d) (fixed : τ d=d) (eq : τ x/x=d^n) :
    ∃ y ∈ P, J y=y⁻¹ ∧ τ y/y=d^(n*2) ∧
      ∀ f : G →* F, f x=1 → f d=1 → f y=1 := by
  refine ⟨x^2/d^t,P.div_mem (P.pow_mem px 2) (sign ▸ P.mul_mem px pj),?_,?_,?_⟩
  · apply eq_inv_of_mul_eq_one_left
    rw [map_div,map_pow,map_zpow,jd,div_mul_div_comm,←mul_pow,mul_comm (J x),sign,sq,div_self']
  · rw [map_div,map_pow,map_zpow,fixed,div_div_div_cancel_right,←div_pow,eq,zpow_mul]
    norm_num
  · intro f fx fd
    rw [map_div,map_pow,map_zpow,fx,fd,one_pow,one_zpow,div_one]

theorem invert [hp : Fact q.Prime] {n : ℤ} (hn : ¬(q:ℤ) ∣ n)
    {x d : G} (tors : d^q=1) (eq : τ x/x=d^n) : ∃ m : ℤ, τ (x^m)/x^m=d := by
  have prime : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨u,v,uv⟩ := prime.coprime_iff_not_dvd.mpr hn
  refine ⟨v,?_⟩
  rw [map_zpow,←div_zpow,eq,←zpow_mul,mul_comm n,
    show v*n=1-u*q by linear_combination uv,zpow_sub,zpow_one,mul_comm u (q:ℤ),
    zpow_mul,zpow_natCast,tors,one_zpow,inv_one,mul_one]

#print axioms signed
#print axioms invert

end
end Proofs.Beal.VariableOrbitFixedNormalize
