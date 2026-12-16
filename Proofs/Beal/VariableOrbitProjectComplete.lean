module

public import Proofs.Beal.VariableOrbitProjectResidue
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.Tactic

/-! # Completeness and locality for the translated cyclotomic coordinate -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectComplete
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000

open AdicCompletion VariableWitt VariableAmbient VariableIntegral
open VariableOrbitProjectOrder VariableOrbitProjectResidue
set_option synthInstance.maxHeartbeats 160000
section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

/-- A finite module over a complete Noetherian ring is complete:
the canonical map is the scalar-extension map followed by the
tensor-product comparison. -/
theorem finite_module [IsNoetherianRing A] [IsAdicComplete I A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    IsAdicComplete I M := by
  apply of_bijective_iff.mp
  let e := ofTensorProductEquivOfFiniteNoetherian I M
  let k := TensorProduct.congr (ofLinearEquiv I A) (LinearEquiv.refl A M)
  have eq : ⇑(of I M) = ⇑e ∘ ⇑k ∘ ⇑(TensorProduct.lid A M).symm := by
    funext x
    apply e.symm.injective
    rw [Function.comp_apply,LinearEquiv.symm_apply_apply]
    simp [e,k]
    rfl
  rw [eq]
  exact e.bijective.comp (k.bijective.comp (TensorProduct.lid A M).symm.bijective)

/-- Passing from an ideal power to the original ideal just reindexes
Cauchy sequences by a cofinal subsequence. -/
theorem power {e : ℕ} (he : 0 < e) (complete : IsAdicComplete (I^e) A) :
    IsAdicComplete I A := by
  rw [isAdicComplete_iff]
  constructor
  · refine ⟨fun x hx => IsHausdorff.haus complete.toIsHausdorff x (fun n => ?_)⟩
    rw [←pow_mul]
    exact hx _
  refine ⟨?_⟩
  intro f hf
  obtain ⟨x,hx⟩ := IsPrecomplete.prec complete.toIsPrecomplete (f:=fun n => f (e*n))
    (fun {i j} hij => by rw [←pow_mul]; exact hf (Nat.mul_le_mul_left _ hij))
  refine ⟨x,fun n => ?_⟩
  have h : n ≤ e*n := Nat.le_mul_of_pos_left n he
  have hn := hx n
  rw [←pow_mul] at hn
  exact (hf h).trans (SModEq.mono (Submodule.pow_smul_top_le I A h) hn)

end

variable (q : ℕ) [hq : Fact q.Prime] (L : Type*) [Field L] [Finite L] [CharP L q]

theorem reverse : (q:order q L) ∣ (1-xiOrder q L)^(q-1) := by
  have h : q-1+1=q := Nat.sub_add_cancel hq.out.pos
  rw [show (q:order q L) = ((q-1 : ℕ):order q L) + 1 by exact_mod_cast h.symm]
  have pr : IsPrimitiveRoot (xiOrder q L) (q-1+1) := by rw [h]; exact primitive q L
  rw [←pr.prod_one_sub_pow_eq_order]
  conv_rhs => rw [← Finset.card_range (q-1), ← Finset.prod_const]
  refine Finset.prod_dvd_prod_of_dvd _ _ ?_
  intro i hi
  replace hi := Finset.mem_range.mp hi
  have co : (i+1).Coprime q := (hq.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega))).symm
  have dv := ((primitive q L).associated_sub_one_pow_sub_one_of_coprime co).symm.dvd
  simpa only [neg_sub] using neg_dvd.mpr (dvd_neg.mpr dv)

theorem ideal :
    (Ideal.span {1-xiOrder q L})^(q-1) = Ideal.span {(q:order q L)} := by
  rw [Ideal.span_singleton_pow,Ideal.span_singleton_eq_span_singleton]
  exact associated_of_dvd_dvd (ramified q L) (reverse q L)

scoped instance complete : IsAdicComplete (Ideal.span {1-xiOrder q L}) (order q L) := by
  apply power _ (Nat.sub_pos_of_lt hq.out.one_lt)
  rw [ideal]
  let _ : Module.Finite (W q L) (order q L) := Module.Finite.of_basis (integralBasis q L).basis
  have h := finite_module (Ideal.span {(q:W q L)}) (order q L)
  have hm := (IsAdicComplete.map_algebraMap_iff (S:=order q L) _ _).mpr h
  rw [Ideal.map_span,Set.image_singleton,map_natCast] at hm
  exact hm

scoped instance localRing : IsLocalRing (order q L) := by
  have eq : RingHom.ker (red q L) = Ideal.span {1-xiOrder q L} := by
    ext x
    rw [RingHom.mem_ker,Ideal.mem_span_singleton,ker]
  have h := RingHom.ker_isMaximal_of_surjective (red q L) (surj q L)
  rw [eq] at h
  exact isLocalRing_of_isAdicComplete_maximal (Ideal.span {1-xiOrder q L})

#print axioms finite_module
#print axioms power
#print axioms reverse
#print axioms ideal
#print axioms complete
#print axioms localRing

end
end Proofs.Beal.VariableOrbitProjectComplete
