module

public import Proofs.Beal.VariableOrbitMotionModel
public import Proofs.Beal.VariableOrbitRayCyclic
import Mathlib.Tactic

/-! # Realize a nontrivial everywhere locally split Kummer class at the chosen places -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitArtinField
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization Polynomial
open VariableExclusion (powerClass)
open VariableOrbitMotionSign (rad irred place)
variable {E K I : Type} [Field E] [NumberField E] [Field K] {q : ℕ} [hq : Fact q.Prime]
    {ζ : E} (hz : IsPrimitiveRoot ζ q) {w : Eˣ} (live : powerClass q w≠1)
include hz live

theorem model (f : I → E →+* K) (kill : ∀ d, powerMap q (f d) (powerClass q w)=1) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L)
      (_ : FiniteDimensional E L) (_ : IsAbelianGalois E L) (_ : IsSplittingField E L (rad q w))
      (τ : Gal(L/E)) (F : I → L →+* K),
      Module.finrank E L=q ∧ τ≠1 ∧ powerMap q (algebraMap E L) (powerClass q w)=1 ∧
      ∀ d u, F d (algebraMap E L u)=f d u := by
  let L := AdjoinRoot (rad q w)
  let _ : Fact (Irreducible (rad q w)) := ⟨irred w live⟩
  let _ : Field L := inferInstanceAs (Field (AdjoinRoot (rad q w)))
  let _ : Algebra E L := inferInstanceAs (Algebra E (AdjoinRoot (rad q w)))
  let P := AdjoinRoot.powerBasis (irred w live).ne_zero
  let _ : Module.Finite E L := P.finite
  let _ : NumberField L := NumberField.of_module_finite E L
  let e := algebraMap E L
  let x : L := AdjoinRoot.root (rad q w)
  have hx : x^q=e (w:E) := root_X_pow_sub_C_pow _ _
  have nx : x≠0 := by
    intro zero
    rw [zero,zero_pow (NeZero.ne q)] at hx
    exact (map_ne_zero e).mpr w.ne_zero hx.symm
  let τ : Gal(L/E) := autAdjoinRootXPowSubC q (w:E) hz.toRootsOfUnity
  have shift : τ x=e ζ*x := by
    rw [show τ x=ζ • x from autAdjoinRootXPowSubC_root (w:E) hz.toRootsOfUnity,Algebra.smul_def]
  have nt : τ≠1 := by
    intro eq
    rw [eq,AlgEquiv.one_apply] at shift
    exact hz.ne_one hq.out.one_lt (e.injective
      ((mul_right_cancel₀ nx (shift.symm.trans (one_mul x).symm)).trans (map_one e).symm))
  have deg : Module.finrank E L=q := by
    rw [P.finrank,AdjoinRoot.powerBasis_dim,rad,Polynomial.natDegree_X_pow_sub_C]
  have hζ : (primitiveRoots q E).Nonempty := ⟨ζ,(mem_primitiveRoots hq.out.pos).mpr hz⟩
  have split : IsSplittingField E L (rad q w) := isSplittingField_AdjoinRoot_X_pow_sub_C hζ (irred w live)
  choose F hF using fun d => place w (f d) (kill d)
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,(VariableOrbitRayCyclic.abelian deg τ nt).1,split,τ,F,deg,nt,
    (VariableOrbitMotionDescent.test w e).mpr ⟨x,hx.symm⟩,hF⟩

#print axioms model

end
end Proofs.Beal.VariableOrbitArtinField
