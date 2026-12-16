module

public import Proofs.Beal.VariableCharacter
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # An untraced signed digit loses at most one dimension

Keep the scalar multiplying the two normalized moments in the residue
field. Eliminating the Artin-Schreier variable gives a linearized
polynomial over the prime field. Its kernel is contained in one line.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankDigit
noncomputable section
open VariableCharacter Finset

variable (q : ℕ) [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharP K q] [Algebra (ZMod q) K]

/-- The first moment B and total moment M are scaled together. -/
def digit (s B M : K) : K →ₗ[ZMod q] K where
  toFun t := (s*B+M)^q * t^q - M*s^(q-1)*t
  map_add' x y := by rw [add_pow_char x y]; ring
  map_smul' a x := by
    rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def,mul_pow,←map_pow,ZMod.pow_card]
    ring

theorem formula (s B M t : K) :
    digit q s B M t = resultant q s (t*B) (t*M) := by
  change (s*B+M)^q * t^q - M*s^(q-1)*t = _
  rw [resultant,show s*(t*B)+t*M = (s*B+M)*t by ring,mul_pow]
  ring

section Rank
variable {s B : K} (ns : s≠0) (nb : B≠0) (M : K)
include ns nb

theorem line {x y : K} (nx : x≠0)
    (hx : digit q s B M x=0) (hy : digit q s B M y=0) :
    ∃ c : ZMod q, c • x=y := by
  change (s*B+M)^q * x^q - M*s^(q-1)*x=0 at hx
  change (s*B+M)^q * y^q - M*s^(q-1)*y=0 at hy
  have nz : s*B+M≠0 := by
    intro h
    have nm : M≠0 := by
      intro e
      rw [e,add_zero] at h
      exact mul_ne_zero ns nb h
    rw [h,zero_pow hq.out.ne_zero,zero_mul,zero_sub,neg_eq_zero] at hx
    exact mul_ne_zero (mul_ne_zero nm (pow_ne_zero _ ns)) nx hx
  have fixed : (y/x)^q=y/x := by
    rw [div_pow,div_eq_div_iff (pow_ne_zero _ nx) nx]
    apply mul_left_cancel₀ (pow_ne_zero q nz)
    linear_combination x*hy - y*hx
  let i := algebraMap (ZMod q) K
  have low := (Subfield.mem_bot_iff_pow_eq_self K q).mpr fixed
  obtain ⟨c,hc⟩ := RingHom.mem_fieldRange.mp ((bot_le : (⊥ : Subfield K) ≤ i.fieldRange) low)
  exact ⟨c,by rw [Algebra.smul_def];exact (eq_div_iff nx).mp hc⟩

variable {V : Type*} [AddCommGroup V] [Module (ZMod q) V]
    (f : V →ₗ[ZMod q] K) (hf : Function.Injective f)

include hf in
theorem kernel_comp :
    Module.finrank (ZMod q) (LinearMap.ker ((digit q s B M).comp f)) ≤ 1 := by
  let S := LinearMap.ker ((digit q s B M).comp f)
  by_cases h : ∃ x : S, f x≠0
  · obtain ⟨x,nx⟩ := h
    apply finrank_le_one x
    intro y
    obtain ⟨c,e⟩ := line q ns nb M nx (y:=f y) x.property y.property
    refine ⟨c,Subtype.ext (hf ?_)⟩
    change f (c • (x:V)) = f y
    rwa [map_smul]
  push Not at h
  apply finrank_le_one (0:S)
  intro y
  refine ⟨0,Subtype.ext (hf ?_)⟩
  exact (h _).trans (h y).symm

theorem kernel : Module.finrank (ZMod q) (LinearMap.ker (digit q s B M)) ≤ 1 :=
  kernel_comp q ns nb M LinearMap.id Function.injective_id

variable [Module.Finite (ZMod q) V]
include hf

theorem rank :
    Module.finrank (ZMod q) V ≤
      Module.finrank (ZMod q) (LinearMap.range ((digit q s B M).comp f)) + 1 := by
  have t := ((digit q s B M).comp f).finrank_range_add_finrank_ker
  exact t.ge.trans (Nat.add_le_add_left (kernel_comp q ns nb M f hf) _)

theorem card :
    Nat.card V ≤ q * Nat.card (LinearMap.range ((digit q s B M).comp f)) := by
  rw [Module.natCard_eq_pow_finrank (K:=ZMod q) (V:=V),
    Module.natCard_eq_pow_finrank (K:=ZMod q) (V:=LinearMap.range ((digit q s B M).comp f)),
    Nat.card_zmod,←pow_succ']
  exact Nat.pow_le_pow_right hq.out.pos (rank q ns nb M f hf)

end Rank

variable {L : Type*} [Field L] [CharP L q]

/-- Eliminate the prime-field multiples of the branch digit. -/
def push (s : L) : L →+ L where
  toFun y := y*s^(q-1)-y^q
  map_zero' := by simp [hq.out.ne_zero]
  map_add' x y := by rw [add_pow_char x y]; ring

theorem branch (s : L) : push q s (2*s)=0 := by
  change 2*s*s^(q-1)-(2*s)^q=0
  rw [mul_pow,show (2:L)^q=2 from map_ofNat (frobenius L q) 2,mul_assoc,←pow_succ',
    Nat.sub_add_cancel hq.out.one_le,sub_self]

/-- The combined signed reading before projection to a trace, expressed
over the small residue field even when the samples live in an extension. -/
theorem reading (i : K →+* L) {ι : Type*} (I : Finset ι) (w : ι → ℤ) (x : ι → L)
    (E a : K) (v : ℕ → K)
    (mom : ∀ j < q/2, combine I w x (moment q j) = i (a*v j)) :
    push q (i (shift q E)) (combine I w x (signedDigit q (i E))) =
      2 * i (digit q (shift q E) (v 0) (∑ j ∈ range (q/2), v j) a) := by
  have base : i (shift q E)=shift q (i E) := by
    simp only [shift,map_sub,map_sum,map_inv₀,map_natCast]
  have total : ∑ j ∈ range (q/2), combine I w x (moment q j) =
      i (a*∑ j ∈ range (q/2), v j) := by
    rw [Finset.mul_sum,map_sum]
    exact sum_congr rfl fun j hj => mom j (mem_range.mp hj)
  have h₀ := mom 0 (by have := hq.out.two_le; omega)
  rw [combine_first I w x hq.out] at h₀
  have d : i (digit q (shift q E) (v 0) (∑ j ∈ range (q/2), v j) a) =
      resultant q (i (shift q E)) (combine I w x id - (combine I w x id)^q)
        (i (a*∑ j ∈ range (q/2), v j)) := by
    rw [formula,h₀]
    simp only [resultant,map_sub,map_pow,map_add,map_mul]
  rw [d,resultant_eq hq.out,combine_digit I w x hq.out,total,←base]
  dsimp only [push,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [mul_pow (2:L),show (2:L)^q=2 from map_ofNat (frobenius L q) 2]
  ring

#print axioms formula
#print axioms line
#print axioms kernel
#print axioms rank
#print axioms card
#print axioms branch
#print axioms reading

end
end Proofs.Beal.VariableOrbitRankDigit
