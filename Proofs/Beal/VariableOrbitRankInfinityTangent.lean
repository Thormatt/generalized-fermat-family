module

public import Proofs.Beal.VariableOrbitRankInfinityWitt
public import Proofs.Beal.VariableOrbitRankKlein
import Mathlib.Tactic

/-! # The signed tangent is a scaled four-direction Klein input -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityTangent
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankProduct (δ R invert)
open VariableOrbitRankInfinityResidue (tangent)
open VariableOrbitRankInfinityPoint (scale)
open VariableOrbitRayOrbitSum (phase)
open VariableOrbitRankInfinityDistinct (J L Labels)
open VariableOrbitRankInfinitySign (delta_inv)
variable {K : Type*} [Field K] {x j k l C D N : K} {p : ℕ}

theorem neg (nx : x≠0) (nj : j≠0) (nk : k≠0) :
    tangent D N C x⁻¹ j⁻¹ k⁻¹ = -tangent D N C x j k := by
  have e (y : K) (h : y≠0) : R x⁻¹ y⁻¹ = -R x y := by
    rw [R,R,←mul_inv,inv_div_inv,←inv_div,invert _ (mul_ne_zero nx h),
      invert _ (div_ne_zero nx h),neg_add]
  rw [tangent,tangent,e j nj,e k nk]
  ring

theorem mirrored (s : Labels p x j k l) : Labels p x⁻¹ j⁻¹ k⁻¹ l⁻¹ := by
  refine ⟨s.xx.inv,s.jj.inv,s.kk.inv,s.ll.inv,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [delta_inv]
  exact s.ja
  exact s.ka
  exact s.la
  exact s.jk
  exact s.jl
  exact s.lk

variable [hp : Fact p.Prime] {w : K}

theorem value (hw : IsPrimitiveRoot w p) (a b c : ZMod p) :
    tangent D N C (phase w a) (phase w b) (phase w c) =
      N/D*(2*C-1)/scale C *
        VariableOrbitRankKlein.tangent (VariableOrbitRankOrbit.tangent w) a b c := by
  unfold tangent VariableOrbitRankKlein.tangent VariableOrbitRankOrbit.tangent R
  rw [sub_eq_add_neg a b,sub_eq_add_neg a c]
  simp only [VariableOrbitRayOrbitSum.add hw.pow_eq_one,VariableOrbitRankOrbit.inverse hw,
    div_eq_mul_inv]
  rfl

theorem directions (big : 32<p) (w : K) :
    phase w (1:ZMod p)=w ∧ phase w (3:ZMod p)=w^3 ∧
    phase w (4:ZMod p)=w^4 ∧ phase w (12:ZMod p)=w^12 := by
  have e (n : ℕ) (h : n<p) : phase w (n:ZMod p)=w^n := by rw [phase,ZMod.val_natCast_of_lt h]
  exact ⟨by simpa using e 1 (by omega),by simpa using e 3 (by omega),
    by simpa using e 4 (by omega),by simpa using e 12 (by omega)⟩

#print axioms neg
#print axioms mirrored
#print axioms value
#print axioms directions

end
end Proofs.Beal.VariableOrbitRankInfinityTangent
