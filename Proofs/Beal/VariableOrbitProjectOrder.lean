module

public import Proofs.Beal.VariableIntegral
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic

/-! # The full Witt cyclotomic ring of integers -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableWitt VariableAmbient VariableIntegral
variable (q : ℕ) [hq : Fact q.Prime] (L : Type*) [Field L] [Finite L] [CharP L q]

theorem closure : order q L = integralClosure (W q L) (T q L) := by
  apply le_antisymm
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (xi_sub_integral q L))
  intro y hy
  exact integral_in_order q L hy

theorem finite : FiniteDimensional (U q L) (T q L) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis (Polynomial.cyclotomic_ne_zero q (U q L))).basis

scoped instance fractions : IsFractionRing (order q L) (T q L) := by
  let _ := finite q L
  apply (congrArg (fun S : Subalgebra (W q L) (T q L) =>
    IsFractionRing S (T q L)) (closure q L)).mpr
  exact integralClosure.isFractionRing_of_finite_extension (U q L) (T q L)

scoped instance closed : IsIntegrallyClosed (order q L) := by
  let _ := finite q L
  apply (congrArg (fun S : Subalgebra (W q L) (T q L) =>
    IsIntegrallyClosed S) (closure q L)).mpr
  exact integralClosure.isIntegrallyClosedOfFiniteExtension (U q L)

theorem primitive : IsPrimitiveRoot (xiOrder q L) q := by
  apply IsPrimitiveRoot.of_map_of_injective (f:=(order q L).val) _ Subtype.val_injective
  change IsPrimitiveRoot ((xiOrder q L : order q L) : T q L) q
  rw [xi_val]
  exact ξ_primitive q L

theorem ramified : (1 - xiOrder q L)^(q-1) ∣ (q : order q L) := by
  have h : q-1+1=q := Nat.sub_add_cancel hq.out.pos
  rw [show (q:order q L) = ((q-1 : ℕ):order q L) + 1 by exact_mod_cast h.symm]
  have pr : IsPrimitiveRoot (xiOrder q L) (q-1+1) := by rw [h]; exact primitive q L
  rw [← pr.prod_one_sub_pow_eq_order]
  conv_lhs => rw [← Finset.card_range (q-1), ← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => one_sub_dvd_one_sub_pow _ _

#print axioms closure
#print axioms fractions
#print axioms closed
#print axioms primitive
#print axioms ramified

end
end Proofs.Beal.VariableOrbitProjectOrder
