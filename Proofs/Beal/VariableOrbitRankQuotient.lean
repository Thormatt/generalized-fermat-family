module

public import Proofs.Beal.VariableSplitThirdChain
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic

/-! # Local classes modulo a detected branch generator

Quotient both the class group and the signed target by the indicated
cyclic subgroups. The signed value of the generator detects every
nontrivial power of it, so the rotation difference is injective after
passing to the quotient. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankQuotient
noncomputable section
open VariableSplitThirdChain Finset

variable {J H : Type*} [CommGroup J] [CommGroup H] {q : ℕ}

abbrev ModOut (T : J) := J ⧸ Subgroup.zpowers T
abbrev proj (T : J) : J →* ModOut T := QuotientGroup.mk' (Subgroup.zpowers T)

theorem ker (T x : J) (e : proj T x = 1) : ∃ n : ℤ, x = T^n := by
  obtain ⟨n,h⟩ := (QuotientGroup.eq_one_iff _).mp e
  exact ⟨n,h.symm⟩

theorem kill (T : J) : proj T T = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers T)

def signed (χ : J →* H) (T : J) : ModOut T →* ModOut (χ T) :=
  QuotientGroup.map _ _ χ (by
    rintro _ ⟨n,rfl⟩
    exact ⟨n,(map_zpow χ T n).symm⟩)

theorem signed_proj (χ : J →* H) (T x : J) :
    signed χ T (proj T x) = proj (χ T) (χ x) := rfl

theorem ann (χ : J →* H) (T : J) (exp : ∀ x, χ x ^ q = 1)
    (x : ModOut T) : signed χ T x ^ q = 1 := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers T) x
  rw [signed_proj,← map_pow,exp,map_one]

variable (ρ : J →* J) {T : J} (fix : ρ T = T)

def rotate : ModOut T →* ModOut T :=
  QuotientGroup.map _ _ ρ (by
    rintro _ ⟨n,rfl⟩
    exact ⟨n,by rw [map_zpow,fix]⟩)

theorem rotate_proj (x : J) : rotate ρ fix (proj T x) = proj T (ρ x) := rfl

theorem difference_proj (x : J) : D (rotate ρ fix) (proj T x) = proj T (D ρ x) := by
  rw [D_apply,D_apply,rotate_proj,map_div]

theorem orbit (norm : ∀ x, ∏ i ∈ range q, ρ^[i] x = 1) (x : ModOut T) :
    ∏ i ∈ range q, (rotate ρ fix)^[i] x = 1 := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers T) x
  have step (i : ℕ) : (rotate ρ fix)^[i] (proj T x) = proj T (ρ^[i] x) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,rotate_proj,Function.iterate_succ_apply']
  change ∏ i ∈ range q, (rotate ρ fix)^[i] (proj T x) = 1
  simp only [step,←map_prod,norm,map_one]

theorem invariant (χ : J →* H) (inv : ∀ x, χ (ρ x) = χ x) (x : ModOut T) :
    signed χ T (rotate ρ fix x) = signed χ T x := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers T) x
  rw [rotate_proj,signed_proj,signed_proj,inv]

theorem injective [Fact q.Prime] (χ : J →* H) (inv : ∀ x, χ (ρ x) = χ x)
    (gen : ∀ x, ρ x=x → ∃ n : ℤ, x=T^n) (tors : T^q=1) (nz : χ T≠1) :
    Function.Injective (D (rotate ρ fix)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x e
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers T) x
  rw [difference_proj] at e
  obtain ⟨n,en⟩ := ker T _ e
  have ev : χ T ^ n = 1 := by rw [←map_zpow,←en,D_apply,map_div,inv,div_self']
  have ord : orderOf (χ T) = q := orderOf_eq_prime (by rw [←map_pow,tors,map_one]) nz
  rw [←orderOf_dvd_iff_zpow_eq_one,ord] at ev
  obtain ⟨k,hk⟩ := ev
  rw [hk,zpow_mul,zpow_natCast,tors,one_zpow,D_apply] at en
  obtain ⟨m,hm⟩ := gen x (div_eq_one.mp en).symm
  change proj T x = 1
  rw [hm,map_zpow,kill,one_zpow]

#print axioms ker
#print axioms signed_proj
#print axioms ann
#print axioms orbit
#print axioms invariant
#print axioms injective

end
end Proofs.Beal.VariableOrbitRankQuotient
