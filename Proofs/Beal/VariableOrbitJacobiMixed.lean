module

public import Proofs.Beal.VariableOrbitJacobiCharacter
import Mathlib.Tactic

/-! # Mixed Jacobi characters and the no-carry subset -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiMixed
open NumberField VariableOrbitJacobiCharacter
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6000

variable {p ℓ : ℕ} [hp : Fact p.Prime] [hl : Fact ℓ.Prime]
local notation "U" => (ZMod p)ˣ

def lower (k : U) : Finset U :=
  Finset.univ.filter fun i : U => (i:ZMod p).val+((k*i:U):ZMod p).val < p

theorem mem (k i : U) : i ∈ lower k ↔ (i:ZMod p).val+((k*i:U):ZMod p).val < p :=
  by simp [lower]

theorem strict (k : U) (ne : k≠ -1) (i : U) :
    (i:ZMod p).val+((k*i:U):ZMod p).val ≠ p := by
  intro eq
  have h := congrArg (Nat.cast : ℕ → ZMod p) eq
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_self] at h
  apply ne
  apply mul_right_cancel (b:=i)
  rw [neg_one_mul]
  apply Units.ext
  rw [Units.val_neg]
  exact eq_neg_of_add_eq_zero_right h

theorem opposite (k : U) (ne : k≠ -1) (i : U) (miss : i ∉ lower k) :
    -i ∈ lower k := by
  have ni : NeZero (i:ZMod p) := ⟨i.ne_zero⟩
  have nk : NeZero ((k*i:U):ZMod p) := ⟨(k*i).ne_zero⟩
  rw [mem,mul_neg,Units.val_neg,Units.val_neg,ZMod.val_neg_of_ne_zero (i:ZMod p),
    ZMod.val_neg_of_ne_zero ((k*i:U):ZMod p)]
  rw [mem] at miss
  have t := strict k ne i
  have a := (i:ZMod p).val_lt
  have b := ((k*i:U):ZMod p).val_lt
  omega

variable {K : Type*} [Field K] {z : K} {hz : IsPrimitiveRoot z p}
    {φ : 𝓞 K →+* ZMod ℓ} {χ : MulChar (ZMod ℓ) (𝓞 K)}

def twist (χ : MulChar (ZMod ℓ) (𝓞 K)) (k : U) := χ^(k:ZMod p).val

theorem primitive (fit : Fits hz φ χ) (nontriv : χ≠1) : IsPrimitiveRoot χ p := by
  rw [IsPrimitiveRoot.iff_orderOf]
  apply orderOf_eq_prime _ nontriv
  apply MulChar.ext
  intro x
  obtain ⟨n,e,_⟩ := fit x
  rw [MulChar.pow_apply_coe,e,pow_right_comm,hz.toInteger_isPrimitiveRoot.pow_eq_one,
    one_pow,MulChar.one_apply_coe]

theorem nontrivial (fit : Fits hz φ χ) (nontriv : χ≠1) (k : U) (ne : k≠ -1) :
    twist χ k≠1 ∧ χ * twist χ k≠1 := by
  have h := primitive fit nontriv
  constructor
  · exact (h.pow_of_coprime _ (ZMod.val_coe_unit_coprime k)).ne_one hp.out.one_lt
  · intro e
    rw [twist,←pow_succ',h.pow_eq_one_iff_dvd,←ZMod.natCast_eq_zero_iff,
      Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] at e
    apply ne
    apply Units.ext
    rw [Units.val_neg,Units.val_one]
    exact eq_neg_of_add_eq_zero_left e

#print axioms strict
#print axioms opposite
#print axioms primitive
#print axioms nontrivial
end
end Proofs.Beal.VariableOrbitJacobiMixed
