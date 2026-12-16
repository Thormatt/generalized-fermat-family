module

public import Proofs.Beal.VariableOrbitUnitTarget
import Mathlib.Tactic

/-! # Local units for the signed arguments

The order of X may be divisible by the residue characteristic.
The identity 1-X ∣ 1-X^(2q) gives a unit whenever p is a local unit,
including in residue characteristics two and q.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUnitLocal
noncomputable section
open NumberField IsDedekindDomain VariableOrbitUnitTarget
set_option maxHeartbeats 700000

variable {p q : ℕ} [hp : Fact p.Prime] {M : Type*} [Field M]
  {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (V : Valuation M Γ)

theorem root {x : M} (h : IsPrimitiveRoot x p) : V x=1 :=
  (pow_eq_one_iff_of_nonneg zero_le hp.out.ne_zero).mp (by rw [←map_pow,h.pow_eq_one,map_one])

theorem diff {x : M} (h : IsPrimitiveRoot x p) (hu : V p=1) : V (1-x)=1 := by
  have hx := root V h
  apply le_antisymm (V.map_sub_le (map_one V).le hx.le)
  have sum : (p:M) = ∑ i ∈ Finset.range p,
      (1-x)*(∑ j ∈ Finset.range i, x^j) := by
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib,h.geom_sum_eq_zero hp.out.one_lt,sub_zero]
    simp
  rw [←hu,sum]
  apply V.map_sum_le
  intro i _
  rw [map_mul]
  exact mul_le_of_le_one_right zero_le (V.map_sum_le fun _ _ => by simp [hx])

variable [hq : Fact q.Prime]

theorem atom {X : M} (h : IsPrimitiveRoot (X^(2*q)) p) (hu : V p=1) :
    V X=1 ∧ V (1-X)=1 := by
  have hx : V X=1 := (pow_eq_one_iff_of_nonneg zero_le
      (Nat.mul_ne_zero (by decide : 2≠0) hq.out.ne_zero)).mp
    (by rw [←map_pow]; exact root V h)
  refine ⟨hx,le_antisymm (V.map_sub_le (map_one V).le hx.le) ?_⟩
  have h' := diff V h hu
  rw [←mul_neg_geom_sum,map_mul] at h'
  exact h'.symm.trans_le (mul_le_of_le_one_right zero_le
    (V.map_sum_le fun _ _ => by simp [hx]))

theorem units {x : M} (h : Argument p q x) (hu : V p=1) :
    V x = 1 ∧ V (1-x) = 1 := by
  obtain ⟨X,Y,hX,hY,hXY,rfl⟩ := h
  obtain ⟨a,b⟩ := atom V hX hu
  have c := (atom V hY hu).2
  have d := (atom V hXY hu).2
  rw [complement hXY,map_div₀,map_div₀,map_mul,a,b,c,d,mul_one,div_one]
  exact ⟨rfl,rfl⟩

theorem mapped {E : Type*} [Field E] (i : E →+* M) {x : E}
    (h : Argument p q x) (hu : V p=1) :
    V (i x) = 1 ∧ V (i (1-x)) = 1 := by
  rw [map_sub,map_one]
  exact units V (h.map i) hu

theorem finite [NumberField M] (v : HeightOneSpectrum (𝓞 M))
    {x : M} (h : Argument p q x) (hu : (p:𝓞 M) ∉ v.asIdeal) :
    v.valuation M x = 1 ∧ v.valuation M (1-x) = 1 :=
  units (v.valuation M) h (by
    simpa only [map_natCast] using (v.valuation_eq_one_iff_notMem (K:=M)).mpr hu)

#print axioms units
#print axioms mapped
#print axioms finite
end
end Proofs.Beal.VariableOrbitUnitLocal
