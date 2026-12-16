module

public import Proofs.Beal.VariableOrbitPlaneStrip
import Mathlib.Tactic

/-! # Counting both residue-one conditions and the diagonal -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneUnit

open Finset
open scoped Classical
open VariableOrbitPlaneThin (Clean)
open VariableOrbitPlaneStrip (strip clean)
open VariableOrbitBridgeDiscard (rows columns rows_le)

variable {X : ℕ} {P Q : Finset ℕ}

/-- For large p the quotient q / p suffices to recover q from its
residue. One extra value accounts for q = p. -/
theorem fiber (p : ℕ) (hi : ∀ q ∈ Q, q≤X) :
    #{q ∈ Q | 5*(X.sqrt+1)<p ∧ (p=q ∨ q%p=1)} ≤ 2*(X.sqrt+1) := by
  let S := range (X.sqrt+1)
  let T := S.image fun i => 1+p*i
  have sub : {q ∈ Q | 5*(X.sqrt+1)<p ∧ (p=q ∨ q%p=1)} ⊆ insert p T := by
    intro q h
    obtain ⟨mem,large,eq|eq⟩ := mem_filter.mp h
    · exact mem_insert.mpr (Or.inl eq.symm)
    have cap : q < (X.sqrt+1)*p := calc
      _ ≤ X := hi q mem
      _ < (X.sqrt+1)^2 := Nat.lt_succ_sqrt' _
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
    refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨q/p,mem_range.mpr
      ((Nat.div_lt_iff_lt_mul (by omega : 0<p)).mpr cap),?_⟩))
    exact eq ▸ Nat.mod_add_div q p
  apply (card_le_card sub).trans
  have size : T.card ≤ X.sqrt+1 := card_image_le.trans (card_range _).le
  exact (card_insert_le _ _).trans (by omega)

def Risk (X p q : ℕ) : Prop := p ≤ 5*(X.sqrt+1) ∨ p=q ∨ q%p=1

theorem risk (P : Finset ℕ) (hi : ∀ q ∈ Q, q≤X) :
    #{x ∈ P ×ˢ Q | Risk X x.1 x.2} ≤ Q.card*(6*(X.sqrt+1)) + P.card*(2*(X.sqrt+1)) := by
  let A := {x ∈ P ×ˢ Q | x.1 ≤ 5*(X.sqrt+1)}
  let B := {x ∈ P ×ˢ Q | 5*(X.sqrt+1)<x.1 ∧ (x.1=x.2 ∨ x.2%x.1=1)}
  have sub : {x ∈ P ×ˢ Q | Risk X x.1 x.2} ⊆ A ∪ B := by
    intro x h
    obtain ⟨mem,bad⟩ := mem_filter.mp h
    rcases le_or_gt x.1 (5*(X.sqrt+1)) with low | high
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,low⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem,high,Or.resolve_left bad high.not_ge⟩)
  exact ((card_le_card sub).trans (card_union_le ..)).trans
    (Nat.add_le_add (strip X P Q) (rows_le _ _ _ (fun p _ => fiber p hi)))

theorem count (le : ∀ p ∈ P, p≤X) (hi : ∀ q ∈ Q, q≤X) :
    #{x ∈ P ×ˢ Q | ¬ Clean x.1 x.2} ≤ 8*(X.sqrt+1)*(P.card+Q.card) := by
  let A := {x ∈ P ×ˢ Q | Risk X x.1 x.2}
  let B := {x ∈ P ×ˢ Q | Risk X x.2 x.1}
  have sub : {x ∈ P ×ˢ Q | ¬ Clean x.1 x.2} ⊆ A ∪ B := by
    intro x h
    obtain ⟨mem,bad⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp mem
    rw [mem_union]
    by_cases a : Risk X x.1 x.2
    · exact Or.inl (mem_filter.mpr ⟨mem,a⟩)
    refine Or.inr (mem_filter.mpr ⟨mem,?_⟩)
    by_contra b
    simp only [Risk,not_or,not_le] at a b
    exact bad (clean (le _ hp) (hi _ hq) a.1 b.1 a.2.1 a.2.2 b.2.2)
  have swap : B.card = #{x ∈ Q ×ˢ P | Risk X x.1 x.2} := by
    unfold B
    rw [columns,rows]
  apply ((card_le_card sub).trans (card_union_le ..)).trans
  rw [swap]
  exact (Nat.add_le_add (risk P hi) (risk Q le)).trans_eq (by ring)

#print axioms fiber
#print axioms risk
#print axioms count

end Proofs.Beal.VariableOrbitPlaneUnit
