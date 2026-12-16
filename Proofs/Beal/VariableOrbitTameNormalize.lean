module

public import Proofs.Beal.VariableOrbitDefectAverage
public import Proofs.Beal.VariableOrbitCubicTransfer
public import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic

/-! # Simultaneous normalization at every tame-fixed localization -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTameNormalize
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitDefectAverage (Weights trace)

variable {G F : Type*} [CommGroup G] [CommGroup F]
  (P : Subgroup G) (J S : G →* G) (b : ℕ)

/-- The support, sign and second weight, before imposing a local condition. -/
def space : Subgroup G where
  carrier := {x | x ∈ P ∧ J x=x⁻¹ ∧ S x=x^b}
  one_mem' := ⟨P.one_mem, by simp, by simp⟩
  mul_mem' := by
    rintro x y ⟨px,jx,sx⟩ ⟨py,jy,sy⟩
    exact ⟨P.mul_mem px py,by rw [map_mul,jx,jy,mul_inv],by rw [map_mul,sx,sy,mul_pow]⟩
  inv_mem' := by
    rintro x ⟨px,jx,sx⟩
    exact ⟨P.inv_mem px,by rw [map_inv,jx],by rw [map_inv,sx,inv_pow]⟩

variable {b} {q r a : ℕ} (h : Weights q r a b)
    (tors : ∀ x : G, x^q=1) (order : ∀ x : G, S^[r] x=x)
    (pres : ∀ x ∈ P, S x ∈ P) (comm : Function.Commute J S)

include h tors order pres comm in
theorem average {x : G} (hx : x ∈ P) (sign : S (x*J x) = x*J x) :
    trace S a r x ∈ space P J S b := by
  refine ⟨?_,VariableOrbitDefectAverage.negative S h tors order J comm sign,
    VariableOrbitDefectAverage.eigen S h tors order x⟩
  exact VariableOrbitDefectAverage.stable S a (· ∈ P) P.one_mem
    (fun _ _ => P.mul_mem) (fun z hz => P.pow_mem (pres z hz) a) r hx

/- A stable kernel suffices. No local automorphism needs to be constructed. -/
include h tors order in
theorem local_fixed (f : G →* F) (stable : ∀ z, f z=1 → f (S z)=1)
    {x : G} (fixed : f (S x)=f x) : f (trace S a r x)=1 := by
  have eq : f (S (trace S a r x))=f (trace S a r x) := by
    refine VariableOrbitDefectAverage.stable S a (fun y => f (S y)=f y)
      (by simp) ?_ ?_ r fixed
    · intro y z hy hz
      rw [map_mul,map_mul,map_mul,hy,hz]
    · intro y hy
      have e := stable (S y / y) (by rw [map_div,hy,div_self'])
      rw [map_div,map_div,div_eq_one] at e
      change f (S ((S y)^a))=f ((S y)^a)
      rw [map_pow,map_pow,map_pow,e]
  apply VariableOrbitDefectAverage.trivial h (by rw [←map_pow,tors,map_one])
  rw [←map_pow,←VariableOrbitDefectAverage.eigen S h tors order,eq]

variable (τ : G →* G) (conj : ∀ z, τ (S z)=S (τ^[b] z))

include h tors order pres comm conj in
theorem normalize [Fact q.Prime] {x d : G} (hx : x ∈ P)
    (sign : S (x*J x)=x*J x) (fixed : τ d=d) (base : S d=d)
    {n : ℤ} (hn : ¬(q:ℤ) ∣ n) (eq : τ x/x=d^n) :
    ∃ y ∈ space P J S b, τ y/y=d ∧
      ∀ f : G →* F, (∀ z, f z=1 → f (S z)=1) → f (S x)=f x → f y=1 := by
  have avg := VariableOrbitDefectAverage.defect S h tors τ conj
    (by rw [map_zpow,fixed] : τ (d^n)=d^n) (by rw [map_zpow,base]) eq r
  obtain ⟨k,hk⟩ := VariableOrbitDefectAverage.normalize h τ hn (tors d) avg
  refine ⟨(trace S a r x)^k,(space P J S b).zpow_mem
    (average P J S h tors order pres comm hx sign) k,hk,?_⟩
  intro f stable e
  rw [map_zpow,local_fixed S h tors order f stable e,one_zpow]

#print axioms average
#print axioms local_fixed
#print axioms normalize

end
end Proofs.Beal.VariableOrbitTameNormalize
