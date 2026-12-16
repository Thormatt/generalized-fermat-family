module

public import Proofs.Beal.VariableOrbitRankDual
public import Proofs.Beal.VariableOrbitRankWeight
import Mathlib.Tactic

/-! # Control both signs without assuming a local embedding is stable under conjugation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankSplit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableOrbitRankFiltration (F W)
variable {q i n m : ℕ} {G J L C A U : Type*}
  [CommGroup G] [CommGroup J] [CommGroup L] [CommGroup C] [CommGroup A] [CommGroup U]
set_option maxHeartbeats 1700000
variable (τ : U →* U) (B : Subgroup U)

def both : Subgroup U where
  carrier := {x | x∈B ∧ τ x∈B}
  mul_mem' := by
    rintro x y ⟨hx,tx⟩ ⟨hy,ty⟩
    exact ⟨B.mul_mem hx hy, by rw [map_mul];exact B.mul_mem tx ty⟩
  one_mem' := ⟨B.one_mem,by rw [map_one];exact B.one_mem⟩
  inv_mem' := by
    rintro x ⟨hx,tx⟩
    exact ⟨B.inv_mem hx,by rw [map_inv];exact B.inv_mem tx⟩

def plus : Set U := {x | x∈B ∧ τ x=x}
def minus : Set U := {x | x∈B ∧ τ x=x⁻¹}

theorem recover {x y : U} (odd : Odd q) (ann : ∀ x : U, x^q=1)
    (a : x*τ x=y*τ y) (b : x/τ x=y/τ y) : x=y := by
  have sq : x^2=y^2 := calc
    _ = x*τ x*(x/τ x) := by simp [sq,div_eq_mul_inv,mul_assoc,mul_left_comm]
    _ = y*τ y*(y/τ y) := by rw [a,b]
    _ = _ := by simp [sq,div_eq_mul_inv,mul_assoc,mul_left_comm]
  obtain ⟨k,rfl⟩ := odd
  have eqn : (x^2)^k*x=(y^2)^k*y := by rw [←pow_mul,←pow_mul,←pow_succ,←pow_succ,ann,ann]
  rw [sq] at eqn
  exact mul_left_cancel eqn

theorem embed (odd : Odd q) (ann : ∀ x : U, x^q=1) (inv : Function.Involutive τ) :
    Nonempty (both τ B ↪ plus τ B × minus τ B) := by
  let p (x : both τ B) : plus τ B :=
    ⟨x.val * τ x.val,B.mul_mem x.property.1 x.property.2,by rw [map_mul,inv,mul_comm]⟩
  let m (x : both τ B) : minus τ B :=
    ⟨x.val / τ x.val,B.div_mem x.property.1 x.property.2,by rw [map_div,inv,inv_div]⟩
  refine ⟨⟨fun x => (p x,m x),?_⟩⟩
  intro x y e
  exact Subtype.ext (recover τ odd ann
    (congrArg (fun t : plus τ B × minus τ B => t.1.val) e)
    (congrArg (fun t : plus τ B × minus τ B => t.2.val) e))

variable {μ : Type*} [CommGroup μ] [Finite C] [hq : Fact q.Prime]

def direct (q : ℕ) (j s : MulAut C) : Set C :=
  {x | x^q=1 ∧ j x=x⁻¹ ∧ s x=x}

def dual (μ : Type*) [CommGroup μ] (j s : MulAut C) : Set (C →* μ) :=
  {χ | (∀ x, χ (j x)=(χ x)⁻¹) ∧ (∀ x, χ (s x)=χ x)}

theorem bound (odd : Odd q) (ann : ∀ x : U, x^q=1) (inv : Function.Involutive τ)
    (card : Nat.card μ=q) (j s : MulAut C)
    (it : Function.Involutive j) (is : Function.Involutive s) (com : Function.Commute j s)
    (a : Nonempty (plus τ B ↪ direct q j s)) (b : Nonempty (minus τ B ↪ dual μ j s)) :
    Finite (both τ B) ∧ Nat.card (both τ B) ≤ Nat.card (direct q j s)^2 := by
  have := Nat.finite_of_card_ne_zero (card.symm ▸ hq.out.ne_zero : Nat.card μ ≠ 0)
  have := VariableOrbitRankDual.finiteHom C μ
  obtain ⟨e⟩ := embed τ B odd ann inv
  obtain ⟨p⟩ := a
  obtain ⟨m⟩ := b
  let _ := Finite.of_injective p p.injective
  let _ := Finite.of_injective m m.injective
  refine ⟨Finite.of_injective e e.injective,(Nat.card_le_card_of_injective e e.injective).trans ?_⟩
  rw [Nat.card_prod,pow_two]
  exact Nat.mul_le_mul (Nat.card_le_card_of_injective p p.injective)
    ((Nat.card_le_card_of_injective m m.injective).trans
      (VariableOrbitRankDual.bound odd card j s it is com))

#print axioms bound

end
end Proofs.Beal.VariableOrbitRankSplit
