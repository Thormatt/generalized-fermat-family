module

public import Proofs.Beal.VariableOrbitRankInfinityReduction
import Mathlib.Tactic

/-! # Reduction of the scaled displacement and the ordinate shift -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityResidue
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankProduct (δ Y Z r)
open VariableOrbitRankCross (cross)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)
open VariableOrbitRankInfinityLinear (step)
open VariableOrbitRankInfinityDepth (leading displacement shift)
variable {R K L : Type*} [CommRing R] [Field K] [Field L]
  {π : R →+* K} {ι : R →+* L}
  {a b c d : L} {u v y z : K} {q m g : ℕ}
set_option maxHeartbeats 1900000
open VariableOrbitRankInfinityReduction (Red UnitsLift)
local notation "rad" => VariableOrbitRankProduct.R
variable {D S N e C x j k l : L} {D₀ N₀ C₀ x₀ j₀ k₀ l₀ : K} (ok : UnitsLift π)

def tangent (D N C x j k : K) :=
  N / D * (2*C-1) / scale C * (rad x j-rad x k)

include ok

theorem scale_red (hc : Red π ι C C₀) (a : C₀≠0) (b : 1-C₀≠0) :
    Red π ι (scale C) (scale C₀) :=
  (((Red.two.mul hc).sub Red.one).pow 2).neg.div
    (hc.mul (Red.one.sub hc)) ok (mul_ne_zero a b)

theorem pair (hx : Red π ι x x₀) (hj : Red π ι j j₀)
    (nj : j₀≠0) (sum : x₀*j₀≠1) (diff : x₀/j₀≠1) :
    Red π ι (rad x j) (rad x₀ j₀) :=
  ((hx.mul hj).ray ok sum).add ((hx.div hj ok nj).ray ok diff)

theorem prod (hD : Red π ι D D₀) (hS : Red π ι S 0)
    (hx : Red π ι x x₀) (hl : Red π ι l l₀)
    (nl : l₀≠0) (sum : x₀*l₀≠1) (diff : x₀/l₀≠1) :
    Red π ι (Z D S x l) (D₀^2) := by
  have f := (hD.add (hS.mul ((hx.mul hl).ray ok sum))).mul
    (hD.add (hS.mul ((hx.div hl ok nl).ray ok diff)))
  simpa only [Z,Y,zero_mul,add_zero,sq] using f

theorem main (hD : Red π ι D D₀) (hS : Red π ι S 0)
    (hN : Red π ι N N₀) (hx : Red π ι x x₀) (nd : D₀≠0) (sqn : x₀^2≠1)
    (hj : Red π ι (rad x j) (rad x₀ j₀)) (hk : Red π ι (rad x k) (rad x₀ k₀))
    (hl : Red π ι (Z D S x l) (D₀^2)) :
    Red π ι (leading D S N x j k l) (N₀/D₀*(rad x₀ j₀-rad x₀ k₀)) := by
  have f : Red π ι (Y D S (x^2)) D₀ := by
    simpa only [Y,zero_mul,add_zero] using hD.add (hS.mul ((hx.pow 2).ray ok sqn))
  have h := ((hN.mul f).mul (hj.sub hk)).div hl ok (pow_ne_zero _ nd)
  rw [show N₀*D₀*(rad x₀ j₀-rad x₀ k₀)/D₀^2 =
      N₀/D₀*(rad x₀ j₀-rad x₀ k₀) by field_simp] at h
  exact h

theorem reduce (hc : Red π ι C C₀) (he : Red π ι e 0)
    (a : C₀≠0) (b : 1-C₀≠0) (t : 2*C₀-1≠0)
    (hu : Red π ι d (N₀/D₀*(rad x₀ j₀-rad x₀ k₀))) :
    Red π ι (displacement C e d) (tangent D₀ N₀ C₀ x₀ j₀ k₀) ∧
    Red π ι (shift C e d) 0 := by
  have ns : scale C₀≠0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ t)) (mul_ne_zero a b)
  have z := (Red.two.mul hc).sub Red.one
  have A := hc.mul (Red.one.sub hc)
  have U := he.mul hu
  constructor
  · have h := (hu.mul (z.add (A.mul U))).div (scale_red ok hc a b) ok ns
    simp only [zero_mul,mul_zero,add_zero] at h
    unfold tangent
    rw [show N₀/D₀ * (2*C₀-1)/scale C₀*(rad x₀ j₀-rad x₀ k₀) =
        N₀/D₀*(rad x₀ j₀-rad x₀ k₀)*(2*C₀-1)/scale C₀ by ring]
    exact h
  simpa only [shift,zero_mul,mul_zero,zero_div] using (A.neg.mul U).div z ok t

#print axioms pair
#print axioms prod
#print axioms main
#print axioms reduce

end
end Proofs.Beal.VariableOrbitRankInfinityResidue
