module

public import Proofs.Beal.VariableOrbitCompositeCharacter
import Mathlib.Tactic

/-! # Mixed Jacobi characters and the no-carry subset -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeMixed
open NumberField VariableOrbitCompositeCharacter
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6000

variable {N ℓ : ℕ} [NeZero N] [hl : Fact ℓ.Prime]
local notation "U" => (ZMod N)ˣ

def lower (k : U) : Finset U :=
  Finset.univ.filter fun i : U => (i:ZMod N).val+((k*i:U):ZMod N).val < N

theorem mem (k i : U) : i ∈ lower k ↔ (i:ZMod N).val+((k*i:U):ZMod N).val < N :=
  by simp [lower]

theorem strict (k : U) (ne : k≠ -1) (i : U) :
    (i:ZMod N).val+((k*i:U):ZMod N).val ≠ N := by
  intro eq
  have h := congrArg (Nat.cast : ℕ → ZMod N) eq
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_self] at h
  apply ne
  apply mul_right_cancel (b:=i)
  rw [neg_one_mul]
  apply Units.ext
  rw [Units.val_neg]
  exact eq_neg_of_add_eq_zero_right h

theorem opposite (k : U) (ne : k≠ -1) (i : U) (miss : i ∉ lower k) :
    -i ∈ lower k := by
  let _ : Nontrivial (ZMod N) := ⟨⟨k,(-1:U),fun e => ne (Units.ext e)⟩⟩
  have ni : NeZero (i:ZMod N) := ⟨i.ne_zero⟩
  have nk : NeZero ((k*i:U):ZMod N) := ⟨(k*i).ne_zero⟩
  rw [mem,mul_neg,Units.val_neg,Units.val_neg,ZMod.val_neg_of_ne_zero (i:ZMod N),
    ZMod.val_neg_of_ne_zero ((k*i:U):ZMod N)]
  rw [mem] at miss
  have t := strict k ne i
  have a := (i:ZMod N).val_lt
  have b := ((k*i:U):ZMod N).val_lt
  omega

variable {K : Type*} [Field K] {z : K} {hz : IsPrimitiveRoot z N}
    {φ : 𝓞 K →+* ZMod ℓ} {χ : MulChar (ZMod ℓ) (𝓞 K)}

def twist (χ : MulChar (ZMod ℓ) (𝓞 K)) (k : U) := χ^(k:ZMod N).val

theorem nontrivial (fit : Fits hz φ χ) (hφ : IsPrimitiveRoot (φ hz.toInteger) N)
    (large : 2<N) (k : U) (ne : k≠ -1) :
    twist χ k≠1 ∧ χ * twist χ k≠1 := by
  have h := primitive hφ fit
  constructor
  · exact (h.pow_of_coprime _ (ZMod.val_coe_unit_coprime k)).ne_one (by omega)
  · intro e
    rw [twist,←pow_succ',h.pow_eq_one_iff_dvd,←ZMod.natCast_eq_zero_iff,
      Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] at e
    apply ne
    apply Units.ext
    rw [Units.val_neg,Units.val_one]
    exact eq_neg_of_add_eq_zero_left e

#print axioms strict
#print axioms opposite
#print axioms nontrivial
end
end Proofs.Beal.VariableOrbitCompositeMixed
