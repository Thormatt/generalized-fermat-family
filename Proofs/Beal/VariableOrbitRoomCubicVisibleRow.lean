module

public import Proofs.Beal.VariableOrbitRoomCubicWeight
import Mathlib.Tactic

/-! # Nonzero shift from the real dual on a full orbit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicVisibleRow
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8200

open VariableWitt VariableAmbient
open VariableFoldedMatrix
open VariableOrbitRoomCubicWeight (digit weight map_weight)
open VariableOrbitRoomCubicOrient (C)
open VariableOrbitRoomCubicDegree (good square red)
open VariableOrbitRankInfinityPoint (beta)
open VariableOrbitRankInfinityReduction (Red)
open VariableOrbitRankInfinityWitt (units)
open VariableOrbitRankInfinityVisible (Bright)
open VariableOrbitRayShiftDouble (d d_frob d_inv)
open VariableOrbitRayUnitFold (vector)
open VariableOrbitRayUnitDual (Dual)
open VariableOrbitRayShiftOrbit (Full covers)

variable {p q g : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharP K q] [Finite K] {w : K}

theorem frobenius_digit (w : K) (n : ℕ) :
    digit q (w^(q^n)) = (digit q w)^(q^n) := by
  change weight (fun j => d q ((w^(q^n))^j)) =
    (iterateFrobenius K q n).toAddMonoidHom (weight (fun j => d q (w^j)))
  rw [map_weight]
  refine congrArg (weight) (funext fun j => ?_)
  rw [pow_right_comm w (q^n) j,d_frob]
  rfl

variable (odd : Odd q) (hw : IsPrimitiveRoot w p)
include hw odd

theorem inverse_digit : digit q w⁻¹=digit q w := by
  unfold digit
  refine congrArg (weight) (funext fun j => ?_)
  rw [inv_pow]
  by_cases dv : p ∣ j
  · rw [(hw.pow_eq_one_iff_dvd j).mpr dv,inv_one]
  · exact d_inv odd (hw.pow_of_coprime j (hp.out.coprime_iff_not_dvd.mpr dv).symm)

theorem propagate (full : Full p q) (zero : digit q w=0)
    (z : K) (hz : IsPrimitiveRoot z p) : digit q z=0 := by
  obtain ⟨j,lt,eq⟩ := hw.eq_pow_of_pow_eq_one hz.pow_eq_one
  have pos : 0<j := by
    by_contra! e
    rw [show j=0 by omega,pow_zero] at eq
    exact hz.ne_one hp.out.one_lt eq.symm
  obtain ⟨n,e⟩ := covers hw full pos lt
  rw [eq] at e
  have a := frobenius_digit (q:=q) w n
  rw [zero,zero_pow (pow_ne_zero _ hq.out.ne_zero)] at a
  rcases e with e|e
  · rwa [e] at a
  · rwa [e,inverse_digit odd hz] at a

omit odd in
theorem bright (hg : 2*g+1=q) (big : 32<p)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
    (ne : p≠q)
    {D : DigitData p q} {L : ZMod p → ZMod q} {c : ZMod q}
    (dual : Dual (vector D) L c) : Bright q (beta g (C (Z q w))) := by
  have odd : Odd q := ⟨g,hg.symm⟩
  have hz := square hw big
  have full := VariableOrbitRayShiftDual.full (p:=p) (q:=q) (by
    rw [VariableOrbitRayShiftDual.square_order degree,size])
  have nz : digit q (w^2) ≠ 0 := fun bad =>
    VariableOrbitRoomCubicWeight.live hz dual ne big (propagate odd hz full bad)
  have x : Red (ρ q K) (incl q K) (Z q w) w := ⟨liftRoot q w,rfl,residue_liftRoot q w⟩
  have r := red units hw big x
  obtain ⟨a,b,t⟩ := good hw big degree size
  apply (VariableOrbitRankInfinityTest.unit_test hg r a b t).mp
  obtain ⟨u,hu,_,du⟩ := VariableOrbitRoomCubicWeight.product hw odd big
  obtain ⟨v,hv,_⟩ := id r
  have same : v*(1-v)=u := incl_injective q K (by rw [map_mul,map_sub,map_one,hv,hu])
  refine ⟨v,hv,?_⟩
  rw [same]
  intro z
  rw [VariableOrbitRayShiftDigit.D,z,zero_div] at du
  exact nz du.symm

#print axioms propagate
#print axioms bright

end
end Proofs.Beal.VariableOrbitRoomCubicVisibleRow
