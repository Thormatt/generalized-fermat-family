module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Tactic

/-! # Counting the negative characters fixed by the second involution

Restriction to the corresponding signed subgroup is injective because the
integral projector acts on the characters by fourth powers. Characters on
that subgroup factor through its quotient by qth powers. The finite dual
of this quotient has the order of the q-torsion subgroup.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankDual
noncomputable section
set_option maxHeartbeats 1300000

variable {C μ : Type*} [CommGroup C] [CommGroup μ] {q : ℕ}

theorem finiteHom (G H : Type*) [CommGroup G] [Finite G] [CommGroup H] [Finite H] :
    Finite (G →* H) :=
  Finite.of_injective (fun χ : G →* H => (χ : G → H)) DFunLike.coe_injective

theorem enough [IsCyclic μ] (card : Nat.card μ = q) : HasEnoughRootsOfUnity μ q := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=μ)
  refine ⟨⟨g, (hg.trans card) ▸ IsPrimitiveRoot.orderOf g⟩,?_⟩
  apply isCyclic_of_injective ((Units.coeHom μ).comp (rootsOfUnity q μ).subtype)
  exact fun _ _ h => Subtype.ext (Units.ext h)

theorem dual [Finite C] [Finite μ] [IsCyclic μ] [NeZero q] (card : Nat.card μ = q) :
    Nat.card (C →* μ) ≤ Nat.card (powMonoidHom q : C →* C).ker := by
  let f := (powMonoidHom q : C →* C)
  have exp : Monoid.exponent (C ⧸ f.range) ∣ q := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
    exact ⟨x,rfl⟩
  have : HasEnoughRootsOfUnity μ q := enough card
  have : HasEnoughRootsOfUnity μ (Monoid.exponent (C ⧸ f.range)) :=
    HasEnoughRootsOfUnity.of_dvd μ exp
  have aux (χ : C →* μ) : f.range ≤ χ.ker := by
    rintro _ ⟨x,rfl⟩
    change χ (x^q) = 1
    rw [map_pow,←card]
    exact pow_card_eq_one'
  let lift (χ : C →* μ) := QuotientGroup.lift f.range χ (aux χ)
  have inj : Function.Injective lift := by
    intro χ ψ e
    exact MonoidHom.ext (fun x => DFunLike.congr_fun e (QuotientGroup.mk x))
  have := finiteHom (C ⧸ f.range) μ
  refine (Nat.card_le_card_of_injective lift inj).trans_eq ?_
  rw [Nat.card_congr (MonoidHom.toHomUnitsMulEquiv (G:=C ⧸ f.range) (M:=μ)).toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,←Subgroup.index_eq_card,Subgroup.index_range]

variable (θ σ : MulAut C)

def part : Subgroup C where
  carrier := {x | θ x = x⁻¹ ∧ σ x = x}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨by rw [map_mul,a,c,mul_inv],by rw [map_mul,b,d]⟩
  inv_mem' := by
    rintro x ⟨a,b⟩
    exact ⟨by rw [map_inv,a],by rw [map_inv,b]⟩

variable (it : Function.Involutive θ) (is : Function.Involutive σ) (com : Function.Commute θ σ)
include it is com in
theorem project (x : C) : (x*σ x)/θ (x*σ x) ∈ part θ σ := by
  have s : σ (x*σ x) = x*σ x := by rw [map_mul,is x,mul_comm]
  constructor
  · rw [map_div,it,inv_div]
  · rw [map_div,←com,s]

theorem eval (χ : C →* μ) (neg : ∀ x, χ (θ x) = (χ x)⁻¹) (fix : ∀ x, χ (σ x) = χ x)
    (x : C) : χ ((x*σ x)/θ (x*σ x)) = χ x ^ 4 := by
  rw [map_div,neg,div_inv_eq_mul,map_mul,fix]
  rw [show 4=2+2 by decide,pow_add,sq]

include it is com in
theorem cyclic [Finite C] [Finite μ] [IsCyclic μ] [NeZero q]
    (odd : Odd q) (card : Nat.card μ = q) :
    Nat.card {χ : C →* μ // (∀ x, χ (θ x) = (χ x)⁻¹) ∧ (∀ x, χ (σ x) = χ x)} ≤
      Nat.card {x : C // x^q=1 ∧ θ x=x⁻¹ ∧ σ x=x} := by
  let Φ : {χ : C →* μ // (∀ x, χ (θ x) = (χ x)⁻¹) ∧ (∀ x, χ (σ x) = χ x)} →
      (part θ σ →* μ) := fun χ => χ.val.comp (part θ σ).subtype
  have inj : Function.Injective Φ := by
    intro χ ψ h
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    have e := DFunLike.congr_fun h (⟨_,project θ σ it is com x⟩ : part θ σ)
    have e4 : χ.val x ^ 4 = ψ.val x ^ 4 := (eval θ σ _ χ.prop.1 χ.prop.2 x).symm.trans
      (e.trans (eval θ σ _ ψ.prop.1 ψ.prop.2 x))
    have cop : q.Coprime 4 := (Nat.coprime_two_right.mpr odd).pow_right 2
    apply div_eq_one.mp
    exact (pow_eq_one_iff_of_coprime cop).mp
      ⟨by rw [←card]; exact pow_card_eq_one',by rw [div_pow]; exact div_eq_one.mpr e4⟩
  have := finiteHom (part θ σ) μ
  refine (Nat.card_le_card_of_injective Φ inj).trans ((dual card).trans_eq ?_)
  apply Nat.card_congr
  exact { toFun := fun x => ⟨x.val.val,congrArg Subtype.val x.prop,x.val.prop⟩
          invFun := fun x => ⟨⟨x.val,x.prop.2⟩,Subtype.ext x.prop.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

theorem bound [Finite C] [hq : Fact q.Prime] (odd : Odd q) (card : Nat.card μ = q)
    (θ σ : MulAut C) (it : Function.Involutive θ) (is : Function.Involutive σ)
    (com : Function.Commute θ σ) :
    Nat.card {χ : C →* μ // (∀ x, χ (θ x) = (χ x)⁻¹) ∧ (∀ x, χ (σ x) = χ x)} ≤
      Nat.card {x : C // x^q=1 ∧ θ x=x⁻¹ ∧ σ x=x} := by
  have := Nat.finite_of_card_ne_zero (card.symm ▸ hq.out.ne_zero : Nat.card μ ≠ 0)
  have := isCyclic_of_prime_card card
  exact cyclic θ σ it is com odd card

#print axioms dual
#print axioms project
#print axioms cyclic
#print axioms bound

end
end Proofs.Beal.VariableOrbitRankDual
