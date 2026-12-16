module

public import Proofs.Beal.VariableOrbitMotionSign
public import Proofs.Beal.VariableOrbitSumMotion
import Mathlib.Tactic

/-! # A common Kummer model with its sign and all selected places -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionModel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableOrbitSumMotion (Data value)
open VariableOrbitLastBlock (Blocked)
open VariableOrbitMotionSign (rad irred signRoot lift place)

variable {q : ℕ} [hq : Fact q.Prime] {I : Type*}
    {k : Type*} {E : Type} [Field k] [Field E] [NumberField E] [Algebra k E]
    {K : Type*} [Field K]
    {β ζ : E} {c : PowerClasses q E} {i : I → k →+* K}
    (j : E →+* E) (v : Eˣ) (f : I → E →+* K)

theorem model
    (hz : IsPrimitiveRoot ζ q) (live : c≠1) (sign : powerMap q j c=c⁻¹)
    (fix : j.comp (algebraMap k E)=algebraMap k E) (neg : j β= -β)
    (hv : (v:E)=((2*β)⁻¹)^2)
    (base : ∀ d, (f d).comp (algebraMap k E)=i d)
    (kill : ∀ d, powerMap q (f d) c=1) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L) (_ : Algebra k L)
      (_ : IsScalarTower k E L) (D : Data (K:=fun _ => K) L β c i),
      (∀ d u, D.f d (algebraMap E L u)=f d u) ∧
      ∀ d, value D d=powerMap q (f d) (powerClass q v) := by
  obtain ⟨w,rfl⟩ := VariableOrbitInflation.onto c
  let L := AdjoinRoot (rad q w)
  let _ : Fact (Irreducible (rad q w)) := ⟨irred w live⟩
  let _ : Field L := inferInstanceAs (Field (AdjoinRoot (rad q w)))
  let _ : Algebra E L := inferInstanceAs (Algebra E (AdjoinRoot (rad q w)))
  let _ : Algebra k L := inferInstanceAs (Algebra k (AdjoinRoot (rad q w)))
  let _ : IsScalarTower k E L := inferInstanceAs (IsScalarTower k E (AdjoinRoot (rad q w)))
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
  obtain ⟨y,hy⟩ := signRoot j w sign hx
  obtain ⟨J,hJ,_⟩ := lift w (e.comp j) y hy
  choose F hF using fun d => place w (f d) (kill d)
  have ji : J.comp (algebraMap k L)=algebraMap k L := by
    ext1 a
    change J (e (algebraMap k E a))=e (algebraMap k E a)
    rw [hJ,RingHom.comp_apply,show j (algebraMap k E a)=_ from DFunLike.congr_fun fix a]
  have jb : J (e β)= -e β := by rw [hJ,RingHom.comp_apply,neg,map_neg]
  have fe (d) : (F d).comp (algebraMap k L)=i d := by
    ext1 a
    change F d (e (algebraMap k E a))=_
    rw [hF]
    exact DFunLike.congr_fun (base d) a
  let V := Units.map e.toMonoidHom v
  have br : (V:L)=((2*e β)⁻¹)^2 := by
    change e (v:E)=_
    rw [hv,map_pow,map_inv₀,map_mul,map_ofNat]
  have kills : powerMap q e (powerClass q w)=1 := (VariableOrbitMotionDescent.test w e).mpr ⟨x,hx.symm⟩
  let D : Data (K:=fun _ => K) L β (powerClass q w) i :=
    ⟨τ,J,V,F,deg,nt,kills,ji,jb,br,fe⟩
  refine ⟨L,_,_,_,_,_,D,hF,fun d => ?_⟩
  exact congrArg (powerClass q) (Units.ext (hF d (v:E)))

#print axioms model

end
end Proofs.Beal.VariableOrbitMotionModel
