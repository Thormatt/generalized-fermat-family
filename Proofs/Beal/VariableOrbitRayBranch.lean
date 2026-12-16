module

public import Proofs.Beal.VariableOrbitRayAxis
import Mathlib.Tactic

/-! # One residue function for all three branches at a split place

The axis has constant multiplier 2, the ramified infinity branch
has multiplier 1, and the other infinity branch keeps the tame
factor from its coordinate scale.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayBranch
open VariableCusp (Branch infinityTarget axisTarget)
open VariableWitt (ρ)
open VariableWittDisk (value)
open VariableAwayFields (Range)
open VariableSplitSamples (transport)
open VariableSplitWitt (disk origin residue_gamma)
open VariableOrbitRayAxis (ray delta two)
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def scale (p q : ℕ) [Fact q.Prime] (br : Branch) : ZMod q :=
  match br with
  | .axis => 2
  | .unramified => (p:ZMod q)^(VariableRealUnit.scale p q)/2
  | .ramified => 1

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {w : ZMod q}
    (h : Range p q) (br : Branch) (odd : Odd q) (hw : IsPrimitiveRoot w p)

def target : ℕ → ZMod q :=
  transport (ρ q _ (disk h br odd hw).γ)
    (br.target (q/2) (2-(w^q+(w^q)⁻¹)) (ρ q _ (origin p q br w)))

abbrev B := target h br odd hw 0

def S := ∑ j ∈ range (q/2), target h br odd hw j

theorem residue : target h br odd hw =
    transport (value p q br w) (br.target (q/2) (delta w) (-(value p q br w)^2)) := by
  have e : ρ q _ (origin p q br w)= -(value p q br w)^2 := by
    change ρ q _ (-((disk h br odd hw).γ)^2)=_
    rw [map_neg,map_pow,residue_gamma]
  rw [target,residue_gamma,ZMod.pow_card,e,delta]

include h in
theorem conductor : (p:ZMod q) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_prime hp.out]
  exact not_or.mpr ⟨hq.out.ne_one,h.ne⟩

theorem positive (q : ℕ) [hq : Fact q.Prime] : 0<q/2 := by have := hq.out.two_le;omega

include h odd in
theorem scale_ne : scale p q br ≠ 0 := by
  cases br
  · exact two odd
  · exact div_ne_zero (pow_ne_zero _ (conductor h)) (two odd)
  · exact one_ne_zero

theorem formula : B h br odd hw = scale p q br * ray w := by
  rw [B,residue]
  cases br with
  | axis =>
    simpa only [Branch.target,pow_zero,mul_one,scale] using
      VariableOrbitRayAxis.formula odd hw 0 (positive q)
  | unramified =>
    simp only [Branch.target,transport,infinityTarget,ite_true,mul_zero,zero_add,
      pow_one,mul_one,value,Branch.scale,scale,ray]
  | ramified =>
    simp only [Branch.target,transport,infinityTarget,ite_true,mul_zero,zero_add,
      pow_one,mul_one,value,Branch.scale,scale,ray,
      ZMod.pow_card_sub_one_eq_one (two odd),ZMod.pow_card_sub_one_eq_one (conductor h)]

theorem nonzero : B h br odd hw ≠ 0 := by
  rw [formula]
  exact mul_ne_zero (scale_ne h br odd) (VariableOrbitRayAxis.nonzero h.odd hw)

theorem sum_axis : S h .axis odd hw=0 := by
  rw [S,residue,Branch.target]
  exact VariableOrbitRayAxis.sum_zero h.odd odd hw

theorem sum_infinity (off : br ≠ .axis) : S h br odd hw=B h br odd hw := by
  rw [S,B,Finset.sum_eq_single_of_mem 0 (mem_range.mpr (positive q))]
  intro j _ nj
  rw [residue]
  cases br
  · exact (off rfl).elim
  · simp [transport,Branch.target,infinityTarget,nj]
  · simp [transport,Branch.target,infinityTarget,nj]

#print axioms formula
#print axioms nonzero
#print axioms sum_axis
#print axioms sum_infinity
end
end Proofs.Beal.VariableOrbitRayBranch
