module

public import Proofs.Beal.VariableUnits
import Mathlib.Tactic

/-! # The circular subgroup and a prime-conductor class-number interface -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayUnitIndex
open NumberField VariableRealFactor VariableUnits IsCyclotomicExtension
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    {z y : K} (hz : IsPrimitiveRoot z p) (hy : IsPrimitiveRoot y p)
local notation "U" => (O K)ˣ

/-- Only the squared circular units themselves are required. -/
def generated : Subgroup U := Subgroup.closure (Set.range (circular hz))

theorem mem (i : J p) : circular hz i ∈ generated hz :=
  Subgroup.subset_closure (Set.mem_range_self i)

variable [IsCMField K]

/-- Every conductor factor associated to a primitive root is obtained by
multiplying the initial factor by an element of the circular subgroup. -/
theorem ratio : ∃ u : U, u ∈ generated hz ∧ delta hz * (u : O K) = delta hy := by
  obtain ⟨k,lt,eq⟩ := hz.eq_pow_of_pow_eq_one hy.pow_eq_one
  have pos : 0 < k := by
    by_contra! h
    apply hy.ne_one hp.out.one_lt
    rw [←eq,show k=0 by omega,pow_zero]
  have rep : ∃ r, 0<r ∧ (r=1 ∨ r≤(p-1)/2) ∧ (z^r=y ∨ z^r=y⁻¹) := by
    by_cases small : k=1 ∨ k≤(p-1)/2
    · exact ⟨k,pos,small,Or.inl eq⟩
    have odd := hp.out.odd_of_ne_two (by omega)
    obtain ⟨a,ha⟩ := odd
    refine ⟨p-k,by omega,Or.inr (by omega),Or.inr ?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [←eq,←pow_add,Nat.sub_add_cancel lt.le,hz.pow_eq_one]
  obtain ⟨r,nr,bound,sign⟩ := rep
  have value : 2-(z^r+(z^r)⁻¹)=2-(y+y⁻¹) := by
    rcases sign with h|h
    · rw [h]
    · rw [h,inv_inv,add_comm]
  by_cases one : r=1
  · refine ⟨1,(generated hz).one_mem,?_⟩
    apply FaithfulSMul.algebraMap_injective (O K) K
    rw [Units.val_one,mul_one,map_delta,map_delta]
    simpa only [one,pow_one] using value
  let j : J p := ⟨r-2,by omega⟩
  refine ⟨circular hz j,mem hz j,?_⟩
  rw [circular_spec]
  apply FaithfulSMul.algebraMap_injective (O K) K
  rw [map_delta,map_delta,show j.val+2=r from Nat.sub_add_cancel (by omega : 2≤r)]
  exact value

theorem le : generated hy ≤ generated hz := by
  rw [generated,Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  obtain ⟨a,ha,da⟩ := ratio hz hy
  obtain ⟨b,hb,db⟩ := ratio hz (hy.pow_of_coprime _ (coprime_index i))
  have eq : a * circular hy i = b := by
    apply Units.ext
    apply mul_left_cancel₀ (delta_ne_zero hz)
    rw [Units.val_mul,←mul_assoc,da,circular_spec,db]
  rw [show circular hy i = a⁻¹*b by rw [←eq,inv_mul_cancel_left]]
  exact (generated hz).mul_mem ((generated hz).inv_mem ha) hb

theorem generated_eq : generated hz = generated hy :=
  le_antisymm (le hy hz) (le hz hy)

/-- The real class number divides the index of the squared circular units
computed with the canonical root. No normalization by torsion is needed. -/
def Index (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] : Prop :=
  classNumber (F K) ∣ (generated (zeta_spec p ℚ K)).index

variable [IsCyclotomicExtension {p} ℚ K]
local notation "hζ" => zeta_spec p ℚ K

theorem at_root (idx : Index p K) : classNumber (F K) ∣ (generated hz).index := by
  rw [generated_eq hz hζ]
  exact idx

/-- Compare with any subgroup of known index that contains the relative
norms of the geometric sums. This permits extra generators such as torsion. -/
theorem of_family (C : Subgroup U) {k : ℕ}
    (idx : C.index = k * classNumber (F K))
    (family : ∀ i : J p, ∃ u ∈ C, ∃ x : 𝓞 K,
      ((hζ).toInteger-1)*x=(hζ).toInteger^(i.val+2)-1 ∧
      algebraMap (O K) (𝓞 K) (u : O K)=x*IsCMField.ringOfIntegersComplexConj K x) :
    Index p K := by
  have sub : generated hζ ≤ C := by
    rw [generated,Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    obtain ⟨u,hu,x,hx,val⟩ := family i
    have norm : Algebra.intNorm (O K) (𝓞 K) x=(u:O K) := by
      apply FaithfulSMul.algebraMap_injective (O K) K
      rw [map_norm,IsScalarTower.algebraMap_apply (O K) (𝓞 K) K (u:O K),val]
      rfl
    have eq : circular hζ i=u := by
      apply Units.ext
      apply mul_left_cancel₀ (delta_ne_zero hζ)
      rw [circular_spec,←norm]
      have h := congrArg (Algebra.intNorm (O K) (𝓞 K)) hx
      rw [map_mul] at h
      exact h.symm
    exact eq.symm ▸ hu
  exact dvd_trans (show classNumber (F K) ∣ C.index by rw [idx]; exact dvd_mul_left _ _)
    (Subgroup.index_dvd_of_le sub)

#print axioms generated_eq
#print axioms at_root
#print axioms of_family

end
end Proofs.Beal.VariableOrbitRayUnitIndex
