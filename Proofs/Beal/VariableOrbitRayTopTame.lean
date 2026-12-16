module

public import Proofs.Beal.VariableOrbitRayTame
public import Proofs.Beal.VariableDetection
import Mathlib.Tactic

/-! # The tame generator and norm on fixed power classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTopTame

open NumberField VariableCover VariableLocalization VariableExclusion
noncomputable section
set_option maxHeartbeats 1500000

variable {B E : Type*} [Field B] [Field E] [Algebra B E]
    [FiniteDimensional B E] [IsGalois B E]
variable {q g : ℕ} (deg : Module.finrank B E = q-1)
    {ξ : E} (hξ : IsPrimitiveRoot ξ q)
    (gen : IsPrimitiveRoot (g : ZMod q) (q-1)) (τ : Gal(E/B)) (raised : τ ξ = ξ^g)

include deg hξ gen raised in
theorem generates (γ : Gal(E/B)) : ∃ n : ℕ, τ^n = γ := by
  have action (n : ℕ) : (τ^n) ξ = ξ^(g^n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,AlgEquiv.mul_apply,raised,map_pow,ih,← pow_mul,pow_succ]
  have e : ξ^(g^orderOf τ) = ξ^1 := by
    rw [← action,pow_orderOf_eq_one,AlgEquiv.one_apply,pow_one]
  have h : g^orderOf τ ≡ 1 [MOD q] := by
    change g^orderOf τ % q = 1 % q
    have hq : 0 < q := by
      have pos : 0 < q-1 := by rw [← deg]; exact Module.finrank_pos
      omega
    apply hξ.pow_inj (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
    rw [← pow_eq_pow_mod _ hξ.pow_eq_one,← pow_eq_pow_mod _ hξ.pow_eq_one,e]
  have low : q-1 ∣ orderOf τ := by
    apply (gen.pow_eq_one_iff_dvd _).mp
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have card : Nat.card Gal(E/B) = q-1 := (IsGalois.card_aut_eq_finrank B E).trans deg
  have eq : orderOf τ = Nat.card Gal(E/B) :=
    Nat.dvd_antisymm (orderOf_dvd_natCard τ) (card.symm ▸ low)
  have top := (Subgroup.zpowers τ).eq_top_of_card_eq ((Nat.card_zpowers τ).trans eq)
  apply (Submonoid.mem_powers_iff γ τ).mp
  apply (isOfFinOrder_of_finite τ).mem_powers_iff_mem_zpowers.mpr
  rw [top]
  exact Subgroup.mem_top _

def norm (B : Type*) [Field B] [Algebra B E] (y : Eˣ) : Bˣ :=
  Units.map (Algebra.norm B (S := E)) y

theorem norm_eq (y : Eˣ) :
    Units.map (algebraMap B E).toMonoidHom (norm B y) =
      ∏ γ : Gal(E/B), Units.map γ.toRingEquiv.toMonoidHom y := by
  apply Units.ext
  rw [Units.coe_prod]
  exact Algebra.norm_eq_prod_automorphisms B (y:E)

include deg hξ gen raised in
theorem norm_class (y : Eˣ)
    (fix : powerMap q τ.toRingEquiv.toRingHom (powerClass q y) = powerClass q y) :
    powerMap q (algebraMap B E) (powerClass q (norm B y)) = powerClass q y ^ (q-1) := by
  have each (γ : Gal(E/B)) :
      powerClass q (Units.map γ.toRingEquiv.toMonoidHom y) = powerClass q y := by
    obtain ⟨n,rfl⟩ := generates deg hξ gen τ raised γ
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      change powerMap q τ.toRingEquiv.toRingHom
        (powerClass q (Units.map (τ^n).toRingEquiv.toMonoidHom y)) = powerClass q y
      rw [ih,fix]
  change powerClass q (Units.map (algebraMap B E).toMonoidHom (norm B y)) = _
  rw [norm_eq,map_prod]
  simp only [each,Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank,deg]

include deg hξ gen raised in
theorem norm_inverted (j : E ≃+* E) (s : B ≃+* B)
    (compat : ∀ x : B, j (algebraMap B E x) = algebraMap B E (s x))
    (comm : ∀ x : E, j (τ x) = τ (j x))
    (y : Eˣ) (inv : j (y:E) = (y:E)⁻¹) :
    s (norm B y : B) = (norm B y : B)⁻¹ := by
  have each (γ : Gal(E/B)) : j (γ (y:E)) = (γ (y:E))⁻¹ := by
    obtain ⟨n,rfl⟩ := generates deg hξ gen τ raised γ
    induction n with
    | zero => exact inv
    | succ n ih => rw [pow_succ',AlgEquiv.mul_apply,comm,ih,map_inv₀]
  apply (algebraMap B E).injective
  rw [← compat,map_inv₀]
  change j (algebraMap B E (Algebra.norm B (y:E))) = (algebraMap B E (Algebra.norm B (y:E)))⁻¹
  rw [Algebra.norm_eq_prod_automorphisms,map_prod]
  simp only [each,Finset.prod_inv_distrib]

#print axioms norm_class
#print axioms norm_inverted

end
end Proofs.Beal.VariableOrbitRayTopTame
