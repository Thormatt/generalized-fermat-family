module

public import Proofs.Beal.VariableOrbitArtinDetect
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.MathlibFrobeniusHilbertComparison
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalArtin
import Mathlib.Algebra.BigOperators.Finprod

/-! # Detection by finite arithmetic Frobenius

Linux guest only. 2026-12-13 [codex] Astra 6.3, PATH2012.
-/

public section
open NumberField IsDedekindDomain
open scoped IsMulCommutative
open GlobalClassFieldTheory.Reciprocity
open GlobalClassFieldTheory.GlobalClassFields
open ClassFieldTheory.GlobalClassFieldComparison

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

theorem guestDetect : Proofs.Beal.VariableOrbitArtinDetect.Detect := by
  intro E L _ _ _ _ _ _ _ _ w unram lies trivial τ
  obtain ⟨a, ha⟩ := globalArtinMonoidHom_surjective (K := E) (L := L) τ
  rw [← ha, globalArtinMonoidHom_apply]
  have arch : (∏ u : InfinitePlace E,
      chosenInfinitePlaceArtinMonoidHom (K := E) (L := L) u
        (_root_.IdeleGroup.infiniteComponent u a)) = 1 :=
    Finset.prod_eq_one fun u _ =>
      chosenInfinitePlaceArtinMonoidHom_eq_one_of_isComplex
        (K := E) (L := L) u (IsTotallyComplex.isComplex u) _
  rw [arch, one_mul]
  refine finprod_eq_one_of_forall_eq_one fun p => ?_
  have hu : ChosenFinitePlaceIsUnramified (K := E) (L := L) p :=
    chosenFinitePlaceIsUnramified_of_isUnramifiedAt (K := E) (L := L) p (unram _)
  have hf : (finitePlacePrimeArtin (K := E) (L := L) p)⁻¹ = 1 :=
    (arithmeticPrimeArtin_eq_inverse (K := E) (L := L) p).symm.trans
      ((arithmeticPrimeArtin_eq_arithmeticFrobeniusAt p (w p) (lies p) (unram (w p))).trans
        (trivial p))
  rw [chosenFinitePlaceArtin_eq_primeArtin_zpow_of_chosenUnramified p hu,
    inv_eq_one.mp hf, one_zpow]

#check guestDetect
#print axioms guestDetect
