module

public import Proofs.Beal.VariableOrbitRoomCubicRatio
import Mathlib.Tactic

/-! # Lifting the four coefficients of the normalized fraction -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicIntegral
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankInfinityReduction (Red UnitsLift)
open VariableOrbitRankInfinityDistinct (Labels)
open VariableOrbitRankInfinityRatios (edge)
open VariableOrbitRankInfinityResidue (pair)
open VariableOrbitRankInfinityLift (square)
open VariableOrbitRankProduct (r)
open VariableOrbitRoomCubicFraction (frac)
open VariableOrbitRoomCubicPair (Pair)

variable {O K L B : Type*} [CommRing O] [Field K] [Field L] [Field B]
    {π : O →+* K} {ι : O →+* L} (ok : UnitsLift π) (φ : B →+* L)
    {p q m g : ℕ} [hp : Fact p.Prime] [Fact q.Prime] [CharP K q]
    {x j k l N C : B} {x₀ j₀ k₀ l₀ N₀ C₀ : K}
    [IsDomain O] [CharZero O] [IsAdicComplete (Ideal.span {(q:O)}) O]
open VariableOrbitRankProduct (R)
local notation "G" => (N*(R x j-R x k))
local notation "U" => (N*r (x^2))
local notation "H" => (N*r (x*l))
local notation "J" => (N*r (x/l))
local notation "d" => ((q:O)^m)
local notation "E" => ((q:B)^(m+1))
set_option maxHeartbeats 2600000
include ok

theorem lift (inj : Function.Injective ι) (big : 2<p) (large : 7≤q) (hg : 2*g+1=q)
    (hm : 1 ≤ m) (surj : Function.Surjective π) (ker : ∀ y, π y=0 ↔ (q:O)∣y)
    (hn : Red π ι (φ N) N₀) (hc : Red π ι (φ C) C₀)
    (hx : Red π ι (φ x) x₀) (hj : Red π ι (φ j) j₀) (hk : Red π ι (φ k) k₀)
    (hl : Red π ι (φ l) l₀) (s : Labels p x₀ j₀ k₀ l₀) {v w : O}
    (hv : ι v^q=φ (frac C E G U H J)) (hw : ι w^q=φ (frac C E (-G) (-U) (-H) (-J))) :
    ∃ a : O, ι a=φ ((1-2*C)*G) ∧ π a=(1-2*C₀)*(N₀*(R x₀ j₀-R x₀ k₀)) ∧
      Pair π d 1 a ((π a)^2/2) ((π a)^3/6) v w := by
  obtain ⟨_,_,nj,dj⟩ := edge s.xx.pow_eq_one s.jj.pow_eq_one s.ja
  obtain ⟨_,_,nk,dk⟩ := edge s.xx.pow_eq_one s.kk.pow_eq_one s.ka
  obtain ⟨_,_,nl,dl⟩ := edge s.xx.pow_eq_one s.ll.pow_eq_one s.la
  have jj := pair ok hx hj (s.jj.ne_zero hp.out.ne_zero) nj dj
  have kk := pair ok hx hk (s.kk.ne_zero hp.out.ne_zero) nk dk
  obtain ⟨c,ec,rc⟩ := hc
  obtain ⟨a,ea,ra⟩ := hn.mul (jj.sub kk)
  obtain ⟨b,eb,_⟩ := hn.mul ((hx.pow 2).ray ok (square big s.xx))
  obtain ⟨y,ey,_⟩ := hn.mul ((hx.mul hl).ray ok nl)
  obtain ⟨z,ez,_⟩ := hn.mul ((hx.div hl ok (s.ll.ne_zero hp.out.ne_zero)).ray ok dl)
  refine ⟨(1-2*c)*a,?_,?_,?_⟩
  · simp only [map_mul,map_sub,map_one,map_ofNat,ec,ea,VariableOrbitRankInfinitySign.map_R]
  · rw [map_mul,map_sub,map_one,map_mul,map_ofNat,rc,ra]
  · refine VariableOrbitRoomCubicFraction.paired π ι ok inj large hg hm surj ker
      («U»:=b) («H»:=y) («J»:=z) ?_ ?_
    · rw [hv,VariableOrbitRoomCubicRatio.send]
      simp only [ec,ea,eb,ey,ez,map_mul,map_pow,map_natCast,pow_succ',map_sub,
        VariableOrbitRankInfinitySign.map_R,r,map_add,map_div₀,map_one]
    · rw [hw,VariableOrbitRoomCubicRatio.send]
      simp only [ec,ea,eb,ey,ez,map_mul,map_pow,map_natCast,pow_succ',map_sub,map_neg,
        VariableOrbitRankInfinitySign.map_R,r,map_add,map_div₀,map_one]

#print axioms lift

end
end Proofs.Beal.VariableOrbitRoomCubicIntegral
