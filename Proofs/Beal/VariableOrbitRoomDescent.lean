module

public import Proofs.Beal.VariableOrbitRoom
import Mathlib.Tactic

/-! # Fixed Kummer classes descend when tame inversion commutes with residue Frobenius -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomDescent
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization
open VariableExclusion (powerClass)
variable {q : ℕ} [Fact q.Prime]
  {K M : Type*} [Field K] [Field M] (g : K →+* M)
  (σ : K →+* K) (ν ρ : M →+* M)

theorem invariant (compat : ∀ x : K, ν (g x) = g (σ x))
    (fix : ∀ x : K, ρ (g x) = g x)
    (comm : ∀ z, ν (ρ z) = ρ (ν z))
    (desc : ∀ z, ρ z=z → ∃ x, g x=z)
    {ξ : M} (prim : IsPrimitiveRoot ξ q) (flip : ν ξ = ξ⁻¹)
    {x : K} (nx : x≠0) {y : M} (eq : g x=y^q) :
    ∃ w : K, x * σ x=w^q := by
  have ne := (map_ne_zero g).mpr nx
  have nz : y≠0 := by
    intro e
    apply ne
    rw [eq,e,zero_pow (NeZero.ne q)]
  have p : (ρ y/y)^q=1 := by rw [div_pow,←map_pow,←eq,fix,div_self ne]
  obtain ⟨n,_,e⟩ := prim.eq_pow_of_pow_eq_one p
  have inv : ν (ρ y/y) = (ρ y/y)⁻¹ := by rw [←e,map_pow,flip,inv_pow]
  have fixed : ρ (y*ν y)=y*ν y := by
    rw [map_div₀,comm,inv_div,div_eq_div_iff ((map_ne_zero ν).mpr nz)
      ((map_ne_zero ρ).mpr nz)] at inv
    rw [map_mul,mul_comm (ρ y)]
    exact inv
  obtain ⟨w,hw⟩ := desc _ fixed
  exact ⟨w,g.injective (by rw [map_mul,←compat,map_pow,hw,mul_pow,eq,map_pow])⟩

theorem kill (odd : Odd q) (compat : ∀ x : K, ν (g x) = g (σ x))
    (fix : ∀ x : K, ρ (g x) = g x)
    (comm : ∀ z, ν (ρ z) = ρ (ν z))
    (desc : ∀ z, ρ z=z → ∃ x, g x=z)
    {ξ : M} (prim : IsPrimitiveRoot ξ q) (flip : ν ξ = ξ⁻¹)
    {c : PowerClasses q K} (stable : powerMap q σ c=c)
    (zero : powerMap q g c=1) : c=1 := by
  have square : c^2=1 := by
    rw [sq,show c*c=c*powerMap q σ c by rw [stable]]
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective _ c
    obtain ⟨y,hy⟩ := (VariableDetection.trivial_iff q (Units.map g.toMonoidHom v)).mp zero
    change powerClass q v * powerClass q (Units.map σ.toMonoidHom v) = 1
    rw [←map_mul,VariableDetection.trivial_iff]
    exact invariant g σ ν ρ compat fix comm desc prim flip v.ne_zero
      (show g (v:K)=y^q from hy)
  obtain ⟨k,hk⟩ := odd
  have ann := VariableKernel.classes_exponent c
  calc
    c = (c^2)^k*c := by rw [square,one_pow,one_mul]
    _ = c^q := by rw [←pow_mul,←pow_succ,←hk]
    _ = 1 := ann

#print axioms invariant
#print axioms kill

end
end Proofs.Beal.VariableOrbitRoomDescent
