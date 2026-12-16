module

public import Proofs.Beal.VariableOrbitCMBasis
import Mathlib.Tactic

/-! # Integral generators for the quadratic steps -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMIntegral
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open NumberField
open VariableAwayFields (Range z z_primitive xi xi_primitive)
open VariableOrbitRankInvolutions (τ τ_z τ_xi θ_xi)
open VariableOrbitRankSubfield (F θ₀)
open VariableOrbitRankCriterion (D)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)

local notation "L" => F E h
local notation "B₀" => D E h
local notation "ι" => algebraMap (𝓞 L) (𝓞 E)
local notation "φ" => algebraMap (𝓞 B₀) (𝓞 L)

open VariableOrbitCMBasis (Z X generator tame_trace primitive zF action)

theorem neq_inv {k : Type*} [Field k] {l : ℕ} (large : 2<l) {u : k}
    (hu : IsPrimitiveRoot u l) : u ≠ u⁻¹ := by
  intro eq
  have nz := hu.ne_zero (by omega)
  have sqr : u^2=1 := by rw [sq, ← mul_inv_cancel₀ nz]; exact congrArg (u * ·) eq
  exact Nat.not_dvd_of_pos_of_lt (by decide) large (hu.dvd_of_pow_eq_one _ sqr)

private abbrev S := Algebra.adjoin (𝓞 B₀) {Z E h}

private theorem decompose (x : 𝓞 E) :
    ∃ a b : 𝓞 L, a ∈ S E h ∧ b ∈ S E h ∧ ι a + ι b * X E h = x := by
  obtain ⟨t,ht⟩ := tame_trace E h
  have base : x ∈ Algebra.adjoin ℤ {ι (Z E h) * X E h} := by rw [generator]; trivial
  induction base using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨0,Z E h,zero_mem _,Algebra.subset_adjoin (Set.mem_singleton _),by simp⟩
  | algebraMap r => exact ⟨r,0,Subalgebra.intCast_mem _ _,zero_mem _,by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hy
    obtain ⟨c,d,hc,hd,rfl⟩ := hz
    exact ⟨a+c,b+d,add_mem ha hc,add_mem hb hd,by rw [map_add,map_add]; ring⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hy
    obtain ⟨c,d,hc,hd,rfl⟩ := hz
    refine ⟨a*c-b*d,a*d+b*c+b*d*φ t,sub_mem (mul_mem ha hc) (mul_mem hb hd),
      add_mem (add_mem (mul_mem ha hd) (mul_mem hb hc))
        (mul_mem (mul_mem hb hd) ((S E h).algebraMap_mem t)),?_⟩
    simp only [map_sub,map_add,map_mul]
    linear_combination (ι b * ι d) * ht

theorem upper : Algebra.adjoin (𝓞 L) {X E h} = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨a,b,_,_,rfl⟩ := decompose E h x
  exact add_mem (Subalgebra.algebraMap_mem _ a) (mul_mem (Subalgebra.algebraMap_mem _ b)
    (Algebra.subset_adjoin (Set.mem_singleton _)))

theorem lower [ho : Fact (Odd q)] : Algebra.adjoin (𝓞 B₀) {Z E h} = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨a,b,ha,_,e⟩ := decompose E h (ι x)
  have e' := congrArg (algebraMap (𝓞 E) E) e
  rw [map_add,map_mul] at e'
  change algebraMap L E (a:L) + algebraMap L E (b:L) * xi E h = algebraMap L E (x:L) at e'
  have e₂ := congrArg (τ E h) e'
  simp only [map_add,map_mul,VariableOrbitRankSubfield.fixed,τ_xi] at e₂
  have eq := add_left_cancel (e'.trans e₂.symm)
  have bz : algebraMap L E (b:L) = 0 := by
    by_contra ne
    have large : 2<q := by have := hq.out.two_le; obtain ⟨j,hj⟩ := ho.out; omega
    exact neq_inv large (xi_primitive E h) (mul_left_cancel₀ ne eq)
  rw [bz,zero_mul,add_zero] at e'
  have ax : a=x := Subtype.ext ((algebraMap L E).injective e')
  exact ax ▸ ha

theorem lower_trace : ∃ a : 𝓞 B₀, φ a * Z E h = (Z E h)^2+1 := by
  have mem : zF E h + (zF E h)⁻¹ ∈ VariableOrbitRankCriterion.realField E h := by
    rw [VariableOrbitRankCriterion.realField,IntermediateField.mem_fixedField_iff,
      Subgroup.forall_mem_zpowers]
    apply (MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy
      (g:=(θ₀ E h).toRatAlgEquiv)).mpr
    change θ₀ E h (zF E h + (zF E h)⁻¹) = _
    rw [map_add,map_inv₀,action,inv_inv,add_comm]
  let b : B₀ := ⟨_,mem⟩
  have hi : IsIntegral ℤ b := by
    apply (isIntegral_algebraMap_iff (B:=L)).mp
    exact ((primitive E h).isIntegral hp.out.pos).add
      ((primitive E h).inv.isIntegral hp.out.pos)
  refine ⟨⟨b,hi⟩,?_⟩
  apply Subtype.ext
  change (zF E h + (zF E h)⁻¹)*zF E h=(zF E h)^2+1
  rw [add_mul,inv_mul_cancel₀ ((primitive E h).ne_zero hp.out.ne_zero),sq]

#print axioms upper
#print axioms lower
#print axioms lower_trace

end
end Proofs.Beal.VariableOrbitCMIntegral
