module

public import Proofs.Beal.VariableOrbitRankInfinityPower
public import Proofs.Beal.VariableOrbitRankProduct
public import Proofs.Beal.VariableOrbitRaySlopeCharacter
import Mathlib.Tactic

/-! # All nontrivial root labels with a common normalization at infinity -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityLabels
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

open NumberField
open VariableOrbitRankProduct (Y linear)
open VariableOrbitRankInfinityPower (Data)
open VariableOrbitRaySlopeCharacter (aut root)

variable {p q : ℕ} [hp : Fact p.Prime] {a b : ℤ}
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    {z : B} (hz : IsPrimitiveRoot z p) (data : Data p q a b z)
local notation "D" => ((a:B)-b)
local notation "S" => ((a:B)+b)

include hz in
theorem conjugate {x : B} (pow : x^p = 1) (ne : x ≠ 1) :
    ∃ σ : B ≃+* B, σ z = x := by
  obtain ⟨i,hi,e⟩ := hz.eq_pow_of_pow_eq_one pow
  have h : z^(i:ZMod p).val = x := by rw [ZMod.val_natCast_of_lt hi,e]
  have nz : (i:ZMod p) ≠ 0 := by
    intro he
    rw [he,ZMod.val_zero,pow_zero] at h
    exact ne h.symm
  exact ⟨aut B (Units.mk0 _ nz),(root hz (Units.mk0 _ nz)).trans h⟩

include hz data

theorem Ys : ∃ k : ℕ, ∀ {x : B}, x^p=1 → x≠1 →
    Y D S x ≠ 0 ∧ ∃ v : B, (p:B)^k / 2 * Y D S x = v^q := by
  obtain ⟨za,k,v,hv⟩ := data
  refine ⟨k,?_⟩
  intro x pow ne
  obtain ⟨σ,e⟩ := conjugate hz pow ne
  have nz := (map_ne_zero σ).mpr za
  rw [map_add,map_mul,map_intCast,map_intCast,e] at nz
  have image := congrArg σ hv
  rw [map_div₀,map_mul,map_pow,map_natCast,map_add,map_mul,map_intCast,map_intCast,
    map_sub,map_one,e,map_pow] at image
  rw [linear _ _ _ ne]
  refine ⟨div_ne_zero (mul_ne_zero two_ne_zero nz) (sub_ne_zero.mpr ne.symm), σ v,?_⟩
  rw [← image]
  ring

theorem Y_ne {x : B} (pow : x^p=1) (ne : x≠1) : Y D S x ≠ 0 := by
  obtain ⟨_,h⟩ := Ys hz data
  exact (h pow ne).1

theorem ratio {x y : B} (px : x^p=1) (py : y^p=1) (nx : x≠1) (ny : y≠1) :
    ∃ v : B, v^q = Y D S x / Y D S y := by
  obtain ⟨k,h⟩ := Ys hz data
  obtain ⟨u,hu⟩ := (h px nx).2
  obtain ⟨v,hv⟩ := (h py ny).2
  refine ⟨u/v,?_⟩
  rw [div_pow,← hu,← hv,mul_div_mul_left _ _ (div_ne_zero
    (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)) two_ne_zero)]

#print axioms conjugate
#print axioms Ys
#print axioms Y_ne
#print axioms ratio

end
end Proofs.Beal.VariableOrbitRankInfinityLabels
