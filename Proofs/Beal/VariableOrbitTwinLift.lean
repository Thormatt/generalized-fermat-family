module

public import Proofs.Beal.VariableOrbitTwinModel
public import Proofs.Beal.VariableOrbitRankInfinityResidue
import Mathlib.Tactic

/-! # The single-factor displacement and its first residue at infinity -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinLift
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankProduct (Y r)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)
open VariableOrbitRankInfinityLinear (step)
open VariableOrbitRankInfinityDepth (displacement shift)
open VariableOrbitRankInfinityReduction (Red UnitsLift)
open VariableOrbitRankInfinityResidue (scale_red)
open VariableOrbitTwinPoles
open VariableOrbitTwinModel (lead tangent)
variable {R K L : Type*} [CommRing R] [Field K] [Field L]
    {π : R →+* K} {ι : R →+* L} {p : ℕ} [hp : Fact p.Prime]
    {D S N e z : L} {D₀ N₀ z₀ : K} (ok : UnitsLift π)

include ok

omit hp in
theorem cr (big : 7 ≤ p) (hz : Red π ι z z₀) (s : IsPrimitiveRoot z₀ p) :
    Red π ι (C z) (C z₀) :=
  hz.neg.div (Red.one.add (hz.pow 2)) ok (denom s big)

theorem labels_red (o : Bool) (hz : Red π ι z z₀) (s : IsPrimitiveRoot z₀ p) :
    Red π ι (j o z) (j o z₀) ∧ Red π ι (k o z) (k o z₀) ∧ Red π ι (l o z) (l o z₀) := by
  cases o
  · exact ⟨hz,hz.pow 2,hz.pow 4⟩
  · have nz := s.ne_zero hp.out.ne_zero
    exact ⟨hz.pow 2,(hz.pow 2).inv ok (pow_ne_zero _ nz),hz.inv ok nz⟩

theorem leading (o : Bool) (big : 7 ≤ p) (hD : Red π ι D D₀) (hS : Red π ι S 0)
    (hN : Red π ι N N₀) (nd : D₀≠0) (hz : Red π ι z z₀) (s : IsPrimitiveRoot z₀ p) :
    Red π ι (lead D S N o z) (N₀/D₀*V o z₀) := by
  obtain ⟨hj,hk,hl⟩ := labels_red ok o hz s
  obtain ⟨nj,nk,nl⟩ := labels s big o
  have v : Red π ι (V o z) (V o z₀) :=
    (hj.ray ok (nj.ne_one hp.out.one_lt)).sub (hk.ray ok (nk.ne_one hp.out.one_lt))
  have y : Red π ι (Y D S (l o z)) D₀ := by
    simpa only [Y,zero_mul,add_zero] using hD.add (hS.mul (hl.ray ok (nl.ne_one hp.out.one_lt)))
  rw [div_mul_eq_mul_div]
  exact (hN.mul v).div y ok nd

theorem lift (o : Bool) (big : 7 ≤ p) (hD : Red π ι D D₀) (hS : Red π ι S 0)
    (hN : Red π ι N N₀) (nd : D₀≠0) (he : Red π ι e 0)
    (hz : Red π ι z z₀) (s : IsPrimitiveRoot z₀ p) :
    Red π ι (scale (C z)) (scale (C z₀)) ∧
    Red π ι (displacement (C z) e (lead D S N o z)) (tangent D₀ N₀ o z₀) ∧
    Red π ι (shift (C z) e (lead D S N o z)) 0 := by
  have hc := cr ok big hz s
  have a := VariableOrbitTwinCross.ne s big
  have b := VariableOrbitTwinCross.complement s big
  have t := VariableOrbitTwinCross.unit s big
  have sc := scale_red ok hc a b
  have ns : scale (C z₀)≠0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ t)) (mul_ne_zero a b)
  have hu := leading ok o big hD hS hN nd hz s
  have r := (Red.two.mul hc).sub Red.one
  have A := hc.mul (Red.one.sub hc)
  have U := he.mul hu
  refine ⟨sc,?_,?_⟩
  · have h := (hu.mul (r.add (A.mul U))).div sc ok ns
    simp only [zero_mul,mul_zero,add_zero] at h
    rw [tangent,show N₀/D₀ * (2*C z₀-1)/scale (C z₀)*V o z₀ =
        N₀/D₀*V o z₀*(2*C z₀-1)/scale (C z₀) by ring]
    exact h
  simpa only [shift,zero_mul,mul_zero,zero_div] using (A.neg.mul U).div r ok t

#print axioms cr
#print axioms labels_red
#print axioms leading
#print axioms lift

end
end Proofs.Beal.VariableOrbitTwinLift
