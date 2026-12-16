module

public import Proofs.Beal.VariableOrbitOddImage
public import Proofs.Beal.VariableOrbitJacobiExtract
import Mathlib.Tactic

/-! # One large-order Jacobi shift suffices for the entire slope equation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddJacobi
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset NumberField
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitOddImage (Repeat)
open VariableOrbitRayQuotientAction (X nonzero)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
    (lt : q < p) (hl : 2 < q)
    {s : (ZMod p)ˣ} {L : ℕ → ℕ} (test : Certificate q s L)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (he : a^p+b^p=c^q) (hc : c≠0)

include hz lt hl test hg he hc

theorem iterate (n : ℕ) :
    ∃ y : K, X a b (z^((s^n:(ZMod p)ˣ):ZMod p).val) / X a b z = y^q := by
  have po := hp.out.odd_of_ne_two (by omega)
  have qo := hq.out.odd_of_ne_two hl.ne'
  have cop := (Nat.coprime_primes hq.out hp.out).mpr lt.ne
  induction n with
  | zero =>
    refine ⟨1,?_⟩
    rw [pow_zero,Units.val_one,ZMod.val_one,pow_one,div_self (nonzero po hz he hc),one_pow]
  | succ n ih =>
    let i := s^n
    have hw := hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime i)
    obtain ⟨x,hx⟩ := VariableOrbitJacobiExtract.twist hw (by omega) qo cop s test hg he hc
    obtain ⟨y,hy⟩ := ih
    refine ⟨x*y,?_⟩
    rw [mul_pow,←hx,←hy]
    change X a b (z^((s^(n+1):(ZMod p)ˣ):ZMod p).val) / X a b z =
      (X a b ((z^(i:ZMod p).val)^(s:ZMod p).val) / X a b (z^(i:ZMod p).val)) *
      (X a b (z^(i:ZMod p).val) / X a b z)
    rw [div_mul_div_cancel₀ (nonzero po hw he hc),←pow_mul,pow_succ,Units.val_mul,
      ZMod.val_mul,pow_eq_pow_mod ((i:ZMod p).val*(s:ZMod p).val) hz.pow_eq_one]

theorem repeats (n : ℕ) : Repeat q a b z (z^((s^n:(ZMod p)ˣ):ZMod p).val) := by
  obtain ⟨y,hy⟩ := iterate hz lt hl test hg he hc n
  refine ⟨y,?_⟩
  rw [←hy]
  simp only [X,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ac_rfl

/-- One ordinary Jacobi certificate for any automorphism of sufficiently
large order supplies the slope, even when conjugation is unavailable. -/
theorem slope (many : 2*q < orderOf s) :
    VariableSlope.crossDifference q a b = 0 := by
  let f : Fin (orderOf s) → (ZMod p)ˣ := fun i => s^i.val
  have inj : Function.Injective f :=
    fun i j e => Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt e)
  apply VariableOrbitOddImage.cross hz lt (VariableQuotient.coprime_inputs hp.out.ne_zero hg he)
    hl (univ.image f)
  · rwa [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact repeats hz lt hl test hg he hc j.val

#print axioms iterate
#print axioms repeats
#print axioms slope

end
end Proofs.Beal.VariableOrbitOddJacobi
