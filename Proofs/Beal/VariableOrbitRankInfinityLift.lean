module

public import Proofs.Beal.VariableOrbitRankInfinityResidue
public import Proofs.Beal.VariableOrbitRankInfinityChoice
import Mathlib.Tactic

/-! # The two scaled increments with a common lift of the curve parameter -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityLift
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
open VariableOrbitRankInfinityDistinct (Labels)
open VariableOrbitRankInfinityResidue (tangent)
open VariableOrbitRankInfinityRatios (edge)
variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem square (big : 2<p) (hx : IsPrimitiveRoot x₀ p) : x₀^2≠1 :=
  fun h => big.not_ge (Nat.le_of_dvd (by decide : 0<2) ((hx.pow_eq_one_iff_dvd _).mp h))

include ok

theorem cr (hx : Red π ι x x₀) (hj : Red π ι j j₀) (hk : Red π ι k k₀)
    (hl : Red π ι l l₀) (s : Labels p x₀ j₀ k₀ l₀) :
    Red π ι (cross (δ x) (δ j) (δ k) (δ l)) (cross (δ x₀) (δ j₀) (δ k₀) (δ l₀)) :=
  (hx.delta ok (s.xx.ne_zero hp.out.ne_zero)).cr (hj.delta ok (s.jj.ne_zero hp.out.ne_zero))
    (hk.delta ok (s.kk.ne_zero hp.out.ne_zero)) (hl.delta ok (s.ll.ne_zero hp.out.ne_zero)) ok s.jk s.la

theorem values (big : 2<p) (hD : Red π ι D D₀) (hS : Red π ι S 0)
    (hN : Red π ι N N₀) (nd : D₀≠0)
    (hx : Red π ι x x₀) (hj : Red π ι j j₀) (hk : Red π ι k k₀) (hl : Red π ι l l₀)
    (s : Labels p x₀ j₀ k₀ l₀) :
    Red π ι (leading D S N x j k l) (N₀/D₀*(rad x₀ j₀-rad x₀ k₀)) := by
  obtain ⟨_,_,nj,dj⟩ := edge s.xx.pow_eq_one s.jj.pow_eq_one s.ja
  obtain ⟨_,_,nk,dk⟩ := edge s.xx.pow_eq_one s.kk.pow_eq_one s.ka
  obtain ⟨_,_,nl,dl⟩ := edge s.xx.pow_eq_one s.ll.pow_eq_one s.la
  exact VariableOrbitRankInfinityResidue.main ok hD hS hN hx nd (square big s.xx)
    (VariableOrbitRankInfinityResidue.pair ok hx hj (s.jj.ne_zero hp.out.ne_zero) nj dj)
    (VariableOrbitRankInfinityResidue.pair ok hx hk (s.kk.ne_zero hp.out.ne_zero) nk dk)
    (VariableOrbitRankInfinityResidue.prod ok hD hS hx hl (s.ll.ne_zero hp.out.ne_zero) nl dl)

theorem lift (big : 2<p) (hD : Red π ι D D₀) (hS : Red π ι S 0)
    (hN : Red π ι N N₀) (nd : D₀≠0) (he : Red π ι e 0)
    (hx : Red π ι x x₀) (hj : Red π ι j j₀) (hk : Red π ι k k₀) (hl : Red π ι l l₀)
    (s : Labels p x₀ j₀ k₀ l₀)
    (cc : C=cross (δ x) (δ j) (δ k) (δ l))
    (c₀ : C₀=cross (δ x₀) (δ j₀) (δ k₀) (δ l₀)) (t : 2*C₀-1≠0) :
    Red π ι (scale C) (scale C₀) ∧
    Red π ι (displacement C e (leading D S N x j k l)) (tangent D₀ N₀ C₀ x₀ j₀ k₀) ∧
    Red π ι (shift C e (leading D S N x j k l)) 0 := by
  obtain ⟨a,b⟩ := VariableOrbitRankInfinityFour.good c₀ s.ja s.ka s.la s.jk s.jl s.lk
  have hc : Red π ι C C₀ := by rw [cc,c₀]; exact cr ok hx hj hk hl s
  exact ⟨VariableOrbitRankInfinityResidue.scale_red ok hc a b,
    VariableOrbitRankInfinityResidue.reduce ok hc he a b t
      (values ok big hD hS hN nd hx hj hk hl s)⟩

#print axioms lift

end
end Proofs.Beal.VariableOrbitRankInfinityLift
