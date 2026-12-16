module

public import Proofs.Beal.VariableOrbitRankSelection
public import Proofs.Beal.VariableOrbitRayTame
public import Proofs.Beal.VariableKernel
import Mathlib.Tactic

/-! # Signs of the chosen class group characters

Inverting a radical while fixing the qth roots of unity gives the negative
sign on ideal classes. Inverting both gives the positive sign. A tame
weight l on radicals gives weight 1-l on the class group character. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankSign
noncomputable section
open NumberField VariableCover VariableLocalization
open VariableClassAction (action)
open VariableOrbitRankSelection (Weight)
open VariableKernel (classes_exponent)
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTame (gal)

variable {q : ℕ} [hq : Fact q.Prime] {E : Type} [Field E] [NumberField E]
    {ξ : E} {c : PowerClasses q E} {χ : ClassGroup (𝓞 E) →* rootsOfUnity q E}

omit hq [NumberField E] in
theorem period (χ : ClassGroup (𝓞 E) →* rootsOfUnity q E) (C : ClassGroup (𝓞 E)) :
    χ C ^ q = 1 := Subtype.ext (χ C).property

private theorem pred_inv {G : Type*} [DivisionMonoid G] {z : G} (h : z^q=1) :
    z^(q-1)=z⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_succ,Nat.sub_add_cancel hq.out.one_le,h]

theorem negative (weight : Weight ξ c χ) (σ : E ≃+* E) (fix : σ ξ = ξ)
    (inv : powerMap q σ.toRingHom c=c⁻¹) (C : ClassGroup (𝓞 E)) :
    χ (action E σ C) = (χ C)⁻¹ := by
  have sq : (q-1)*(q-1) ≡ 1 [MOD q] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_sub hq.out.one_le,
      ZMod.natCast_self,Nat.cast_one,zero_sub,neg_mul_neg,one_mul]
  rw [weight σ (q-1) 1 (q-1) (by rw [fix,pow_one])
    (inv.trans (pred_inv (classes_exponent c)).symm) sq C,pred_inv (period χ C)]

theorem positive (weight : Weight ξ c χ) (hz : IsPrimitiveRoot ξ q)
    (σ : E ≃+* E) (moved : σ ξ = ξ⁻¹)
    (inv : powerMap q σ.toRingHom c=c⁻¹) (C : ClassGroup (𝓞 E)) :
    χ (action E σ C) = χ C := by
  rw [weight σ (q-1) (q-1) 1 (moved.trans (pred_inv hz.pow_eq_one).symm)
    (inv.trans (pred_inv (classes_exponent c)).symm) (by rw [mul_one]) C,pow_one]

theorem tame (weight : Weight ξ c χ) (σ : E ≃+* E) {g l : ℕ} (le : l≤q)
    (moved : σ ξ=ξ^g) (eig : powerMap q σ.toRingHom c=c^(g^l:ℕ)) (C : ClassGroup (𝓞 E)) :
    χ (action E σ C) = (χ C)^(g^(q-l):ℕ) := by
  apply weight σ (g^l) g (g^(q-l)) moved eig _ C
  rw [←pow_add,Nat.add_sub_of_le le,←ZMod.natCast_eq_natCast_iff,
    Nat.cast_pow,ZMod.pow_card]

theorem signs {p g l : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q) (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (weight : Weight (xi E h) c χ) (le : l≤q)
    (inv : powerMap q (VariableAwayFields.j E h).toRingHom c=c⁻¹)
    (eig : powerMap q (gal h E gen).toRingEquiv.toRingHom c=c^(g^l:ℕ)) :
    (∀ C, χ (action E (VariableAwayFields.j E h) C)=(χ C)⁻¹) ∧
    ∀ C, χ (action E (gal h E gen).toRingEquiv C)=(χ C)^(g^(q-l):ℕ) :=
  ⟨negative weight _ (VariableAwayFields.j_xi E h (xi_primitive E h).pow_eq_one) inv,
    tame weight _ le (VariableOrbitRayTame.raise h gen E (xi_primitive E h).pow_eq_one) eig⟩

#print axioms period
#print axioms negative
#print axioms positive
#print axioms tame
#print axioms signs

end
end Proofs.Beal.VariableOrbitRankSign
