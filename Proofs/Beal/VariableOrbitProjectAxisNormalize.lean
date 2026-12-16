module

public import Proofs.Beal.VariableOrbitProjectAxisRatio
import Mathlib.Tactic

/-! # A family of normalized axis parameters and their conjugation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectAxisNormalize
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitProjectAxisLinear (Data)
open VariableOrbitProjectAxisRatio (shifted ratio)
variable {p q k : ℕ} [hp : Fact p.Prime]

def t {K : Type*} [Field K] (a b : ℤ) (z : K) (h : ZMod p) : K :=
  (b:K) * z^h.val / ((a:K)+b*z^h.val)

variable {K : Type*} [Field K] {a b : ℤ} {z : K} (hz : IsPrimitiveRoot z p)
include hz

theorem phase_add (h i : ZMod p) :
    z^(h+i).val=z^h.val*z^i.val := by
  rw [ZMod.val_add,←pow_eq_pow_mod _ hz.pow_eq_one,pow_add]

theorem phase_neg (h : ZMod p) : z^(-h).val=(z^h.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←phase_add hz,neg_add_cancel,ZMod.val_zero,pow_zero]

theorem conjugate (σ : K →+* K) (inv : σ z=z⁻¹) (a b : ℤ) (h : ZMod p) :
    σ (t a b z h)=t a b z (-h) := by
  simp only [t,map_div₀,map_mul,map_add,map_pow,map_intCast,inv,inv_pow,phase_neg hz]

variable [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (data : Data p q k a b z)
include data

theorem shifts (h : ZMod p) (h0 : h≠0) (h1 : h≠1) (hn : h≠-1) :
    (∃ r : K, r^q=1-t a b z h+t a b z h*z) ∧
    (∃ s : K, s^q=1-t a b z h+t a b z h*z⁻¹) := by
  have nz := (shifted hz data h h0).1
  have ph : z^(1:ZMod p).val=z := by rw [ZMod.val_one,pow_one]
  obtain ⟨r,hr⟩ := ratio hz data (h+1) h (fun e => hn (eq_neg_of_add_eq_zero_left e)) h0
  obtain ⟨s,hs⟩ := ratio hz data (h+-1) h (by rwa [←sub_eq_add_neg,sub_ne_zero]) h0
  refine ⟨⟨r,?_⟩,⟨s,?_⟩⟩
  · rw [hr,phase_add hz,ph,t]
    field_simp
    ring
  rw [hs,phase_add hz,phase_neg hz,ph,t]
  have nz' := hz.ne_zero hp.out.ne_zero
  field_simp
  ring

/-- At all indices excluding 0, 1 and −1, both neighboring ratios are
powers with the same denominator. Their product is the axis equation. -/
theorem normalized (h : ZMod p) (h0 : h≠0) (h1 : h≠1) (hn : h≠-1) :
    t a b z h ≠ 0 ∧ t a b z h ≠ 1 ∧
    ∃ w : K, w^q=1-(2-(z+z⁻¹))*t a b z h*(1-t a b z h) := by
  have nz := (shifted hz data h h0).1
  have az : (a:K)≠0 := Int.cast_ne_zero.mpr data.ha
  have bz : (b:K)≠0 := Int.cast_ne_zero.mpr data.hb
  have zz := hz.ne_zero hp.out.ne_zero
  refine ⟨div_ne_zero (mul_ne_zero bz (pow_ne_zero _ zz)) nz,?_,?_⟩
  · intro e
    have d := (div_eq_iff nz).mp e
    rw [one_mul] at d
    exact az (add_right_cancel (d.symm.trans (zero_add _).symm))
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := shifts hz data h h0 h1 hn
  refine ⟨r*s,?_⟩
  rw [mul_pow,hr,hs]
  field_simp
  ring

#print axioms phase_add
#print axioms phase_neg
#print axioms conjugate
#print axioms shifts
#print axioms normalized

end
end Proofs.Beal.VariableOrbitProjectAxisNormalize
