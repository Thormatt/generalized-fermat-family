module

public import Proofs.Beal.VariableOrbitRankRational
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # At least three dimensions survive the rational Frobenius difference

The rational twist uses a common nonzero multiplier times 1−Frobenius.
The kernel lies in the prime-field line. No bound on the degree of the
ambient residue field is needed.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankDifference
noncomputable section

open VariableOrbitRankRational (labels value)
open VariableOrbitJacobiLinear (Certificate)
set_option maxHeartbeats 1100000

variable (q : ℕ) [hq : Fact q.Prime] {K : Type*} [Field K] [CharP K q] [Algebra (ZMod q) K]
    {c : K}
local notation "Q" => ZMod q

def gap (c : K) : K →ₗ[Q] K where
  toFun x := c*(x-x^q)
  map_add' x y := by rw [add_pow_char x y]; ring
  map_smul' a x := by
    rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def,mul_pow,←map_pow,ZMod.pow_card]
    ring

variable (nz : c ≠ 0)
include nz

theorem fixed {x : K} (h : gap q c x = 0) : x^q = x := by
  change c * (x-x^q) = 0 at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nz)).symm

theorem line {x y : K} (nx : x ≠ 0) (hx : gap q c x = 0) (hy : gap q c y = 0) :
    ∃ a : Q, a • x = y := by
  have f : (y/x)^q = y/x := by rw [div_pow,fixed q nz hy,fixed q nz hx]
  let i := algebraMap Q K
  have low := (Subfield.mem_bot_iff_pow_eq_self K q).mpr f
  obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp ((bot_le : (⊥ : Subfield K) ≤ i.fieldRange) low)
  exact ⟨a,by rw [Algebra.smul_def]; exact (eq_div_iff nx).mp ha⟩

section
variable {V : Type*} [AddCommGroup V] [Module (ZMod q) V] (f : V →ₗ[ZMod q] K)
    (inj : Function.Injective f)
include inj

theorem kernel : Module.finrank Q (LinearMap.ker ((gap q c).comp f)) ≤ 1 := by
  let S := LinearMap.ker ((gap q c).comp f)
  by_cases h : ∃ x : S, f x ≠ 0
  · obtain ⟨x,nx⟩ := h
    apply finrank_le_one x
    intro y
    obtain ⟨a,e⟩ := line q nz nx (y:=f y) x.property y.property
    refine ⟨a,Subtype.ext (inj ?_)⟩
    change f (a • (x:V)) = f y
    rwa [map_smul]
  push Not at h
  apply finrank_le_one (0:S)
  intro y
  exact ⟨0,Subtype.ext (inj ((h _).trans (h y).symm))⟩

variable [Module.Finite (ZMod q) V]

theorem rank : Module.finrank Q V ≤
    Module.finrank Q (LinearMap.range ((gap q c).comp f)) + 1 :=
  ((gap q c).comp f).finrank_range_add_finrank_ker.ge.trans
    (Nat.add_le_add_left (kernel q nz f inj) _)

theorem card : Nat.card V ≤ q * Nat.card (LinearMap.range ((gap q c).comp f)) := by
  rw [Module.natCard_eq_pow_finrank (K:=Q) (V:=V),
    Module.natCard_eq_pow_finrank (K:=Q) (V:=LinearMap.range ((gap q c).comp f)),
    Nat.card_zmod,←pow_succ']
  exact Nat.pow_le_pow_right hq.out.pos (rank q nz f inj)
end

theorem family {I : Type*} [Fintype I] (v : I → K) (ind : LinearIndependent Q v) :
    Fintype.card I ≤
      Module.finrank Q (LinearMap.range ((gap q c).comp (Fintype.linearCombination Q v))) + 1 := by
  simpa only [Module.finrank_pi] using
    rank q nz (Fintype.linearCombination Q v) ind.fintypeLinearCombination_injective

variable {q} {p : ℕ} [Fact p.Prime] {w : K}
local notation "P" => ZMod p

theorem four (hw : IsPrimitiveRoot w p) (big : 32 < p) (ne : p ≠ q)
    (large : 2 < q) {L : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) L)
    (degree : Odd (orderOf (q:P))) (size : 2*orderOf (q:P) = p-1) :
    3 ≤ Module.finrank Q (LinearMap.range ((gap q c).comp
      (Fintype.linearCombination Q (fun i => value w (labels p i))))) := by
  have r := family q nz _ (VariableOrbitRankRational.half hw big ne large base degree size)
  rw [Fintype.card_fin] at r
  omega

#print axioms gap
#print axioms line
#print axioms kernel
#print axioms rank
#print axioms card
#print axioms family
#print axioms four

end
end Proofs.Beal.VariableOrbitRankDifference
