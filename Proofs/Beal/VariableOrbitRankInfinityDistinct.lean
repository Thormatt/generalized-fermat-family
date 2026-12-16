module

public import Proofs.Beal.VariableOrbitRankProduct
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # Two orderings of four root labels and their real coordinates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityDistinct
noncomputable section
set_option maxHeartbeats 1500000

open VariableOrbitRankProduct (δ factor)
open VariableOrbitRankCross (cross)
variable {K : Type*} [Field K]

def J (o : Bool) (z : K) := if o then z^12 else z^3

def L (o : Bool) (z : K) := if o then z^3 else z^12

def C (o : Bool) (z : K) := cross (δ z) (δ (J o z)) (δ (z^4)) (δ (L o z))

structure Labels (p : ℕ) (x j k l : K) : Prop where
  xx : IsPrimitiveRoot x p
  jj : IsPrimitiveRoot j p
  kk : IsPrimitiveRoot k p
  ll : IsPrimitiveRoot l p
  ja : δ j ≠ δ x
  ka : δ k ≠ δ x
  la : δ l ≠ δ x
  jk : δ j ≠ δ k
  jl : δ j ≠ δ l
  lk : δ l ≠ δ k

theorem Labels.swap {p : ℕ} {x j k l : K} (h : Labels p x j k l) : Labels p x l k j :=
  ⟨h.xx,h.ll,h.kk,h.jj,h.la,h.ka,h.ja,h.lk,h.jl.symm,h.jk⟩

variable {p : ℕ} [hp : Fact p.Prime] {z : K} (hz : IsPrimitiveRoot z p)
include hz

theorem distinct {i j : ℕ} (ne : i ≠ j) (lt : i+j < p) :
    δ (z^i) ≠ δ (z^j) := by
  have nz := hz.ne_zero hp.out.ne_zero
  have e := factor (z^i) (z^j) (pow_ne_zero _ nz) (pow_ne_zero _ nz)
  have sum : 1-z^i*z^j ≠ 0 :=
    sub_ne_zero.mpr (by rw [← pow_add]; exact (hz.pow_ne_one_of_pos_of_lt (by omega) lt).symm)
  have diff : 1-z^i/z^j ≠ 0 :=
    sub_ne_zero.mpr (fun h => ne (hz.pow_inj (by omega) (by omega)
      ((div_eq_one_iff_eq (pow_ne_zero _ nz)).mp h.symm)))
  intro h
  rw [h,sub_self,mul_zero] at e
  exact mul_ne_zero sum diff e

theorem labels (big : 32<p) (o : Bool) : Labels p z (J o z) (z^4) (L o z) := by
  have primitive (i : ℕ) (pos : 0 < i) (small : i<p) : IsPrimitiveRoot (z^i) p :=
    hz.pow_of_coprime i (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos small)).symm
  have ne (i : ℕ) (pos : 1 < i) (small : i+1<p) : δ (z^i) ≠ δ z := by
    simpa only [pow_one] using distinct hz pos.ne' small
  have base : Labels p z (z^3) (z^4) (z^12) :=
    ⟨hz,primitive 3 (by decide) (by omega),primitive 4 (by decide) (by omega),
      primitive 12 (by decide) (by omega),ne 3 (by decide) (by omega),
      ne 4 (by decide) (by omega),ne 12 (by decide) (by omega),
      distinct hz (by decide) (by omega),distinct hz (by decide) (by omega),
      distinct hz (by decide) (by omega)⟩
  cases o
  · exact base
  · exact base.swap

#print axioms distinct
#print axioms labels

end
end Proofs.Beal.VariableOrbitRankInfinityDistinct
