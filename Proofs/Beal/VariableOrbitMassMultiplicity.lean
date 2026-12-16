module

public import Proofs.Beal.VariableOrbitMassCorank
public import Proofs.Beal.VariableOrbitMassSylvester
import Mathlib.Tactic

/-! # Each distinct common root in characteristic q contributes one factor of q -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassMultiplicity
noncomputable section
open Polynomial
variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q]

theorem padded (f g : ℤ[X]) {m n : ℕ} (fm : f.natDegree ≤ m) (gn : g.natDegree ≤ n)
    (h : Finset K) (size : h.card ≤ m+n)
    (hf : ∀ x ∈ h, (f.map (Int.castRingHom K)).eval x = 0)
    (hg : ∀ x ∈ h, (g.map (Int.castRingHom K)).eval x = 0) :
    (q:ℤ)^h.card ∣ resultant f g m n := by
  let e := h.equivFin.symm
  let v : Fin h.card → K := fun i => (e i).val
  have inj : Function.Injective v := Subtype.val_injective.comp e.injective
  unfold resultant
  apply VariableOrbitMassCorank.dvd (K:=K)
  rw [← sylvester_map_map,Fintype.card_fin]
  exact VariableOrbitMassSylvester.drop (natDegree_map_le.trans fm) (natDegree_map_le.trans gn)
    v inj size (fun i => hf _ (e i).property) (fun i => hg _ (e i).property)

theorem dvd (f g : ℤ[X]) (h : Finset K) (size : h.card ≤ f.natDegree + g.natDegree)
    (hf : ∀ x ∈ h, (f.map (Int.castRingHom K)).eval x = 0)
    (hg : ∀ x ∈ h, (g.map (Int.castRingHom K)).eval x = 0) :
    (q:ℤ)^h.card ∣ resultant f g :=
  padded f g le_rfl le_rfl h size hf hg

theorem monic (f g : ℤ[X]) (h : Finset K) (unit : f.Monic)
    (hf : ∀ x ∈ h, (f.map (Int.castRingHom K)).eval x = 0)
    (hg : ∀ x ∈ h, (g.map (Int.castRingHom K)).eval x = 0) :
    (q:ℤ)^h.card ∣ resultant f g := by
  refine dvd f g h ?_ hf hg
  have card : h.card ≤ (f.map (Int.castRingHom K)).natDegree := by
    by_contra! gt
    exact (unit.map (Int.castRingHom K)).ne_zero
      (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ h hf gt)
  exact card.trans (natDegree_map_le.trans (Nat.le_add_right _ _))

#print axioms padded
#print axioms dvd
#print axioms monic

end
end Proofs.Beal.VariableOrbitMassMultiplicity
