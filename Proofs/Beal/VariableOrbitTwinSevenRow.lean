module

public import Proofs.Beal.VariableOrbitRoomSafeVanish
public import Proofs.Beal.VariableOrbitRoomSafeReindex
import Mathlib.Tactic

/-! # The conductor-seven transform in a field of characteristic 113

The odd p-part is determined by its value at 2. This coordinate has
cube one even when the character is only defined over a larger field.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinSevenRow
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 220000

open Finset
open VariableOrbitGeneralIntervals (index)
open VariableOrbitUniversalRows (partialSum)

scoped instance p7 : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance p113 : Fact (Nat.Prime 113) := ⟨by decide⟩
scoped instance o113 : Fact (Odd 113) := ⟨by decide⟩

local notation "U" => (ZMod 7)ˣ
local notation "Q" => ZMod 113

def u : U := Units.mk0 2 (by decide)

theorem cube : u^3 = 1 := by decide +kernel

theorem all : (univ : Finset U) = {1,u,-(u^2),u^2,-u,-1} := by
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ,ZMod.card_units]
  decide +kernel

theorem six {A : Type*} [AddCommMonoid A] (f : U → A) :
    ∑ x : U, f x = f 1 + (f u + (f (-(u^2)) + (f (u^2) + (f (-u) + f (-1))))) := by
  rw [all,sum_insert (by decide +kernel),sum_insert (by decide +kernel),
    sum_insert (by decide +kernel),sum_insert (by decide +kernel),
    sum_insert (by decide +kernel),sum_singleton]

theorem indices : index 113 (1:U) = 16 ∧ index 113 u = 32 ∧ index 113 (-(u^2)) = 48 ∧
    index 113 (u^2) = 64 ∧ index 113 (-u) = 80 ∧ index 113 (-1:U) = 96 := by
  decide +kernel

theorem legendre (x : U) :
    legendreSym 7 (x.val.val:ℤ) = if x^3=1 then 1 else -1 := by
  have nz : ((x.val.val:ℤ):ZMod 7) ≠ 0 := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    exact x.ne_zero
  have nn : (x.val.val:ZMod 7) ≠ 0 := by rw [ZMod.natCast_zmod_val]; exact x.ne_zero
  have e : legendreSym 7 (x.val.val:ℤ) = 1 ↔ x^3 = 1 := by
    rw [legendreSym.eq_one_iff' 7 nn,ZMod.euler_criterion _ nn,
      ZMod.natCast_zmod_val,show 7/2 = 3 by decide,
      ←Units.val_pow_eq_pow_val,←Units.val_one (α:=ZMod 7),Units.val_inj]
  split
  next h => exact e.mpr h
  next h => exact (legendreSym.eq_neg_one_iff_not_one 7 nz).mpr (mt e.mp h)

variable {K : Type*} [Field K] [CharP K 113] (φ : U →* K) (sign : φ (-1) = -1)
local notation "ι" => ZMod.castHom (dvd_refl 113) K

omit [CharP K 113] in
theorem third : φ u ^ 3 = 1 := by rw [←map_pow,cube,map_one]

include sign

omit [CharP K 113] in
theorem negative (v : U) : φ (-v) = -φ v := by
  rw [←neg_one_mul v,map_mul,sign,neg_one_mul]

omit [CharP K 113] in
theorem pure (zero : ∑ x : U, (x.val.val:K) * φ x = 0) :
    -5-3*φ u+(φ u)^2=0 := by
  have a : (1:U).val.val = 1 := by decide
  have b : u.val.val = 2 := by decide
  have c : (-(u^2)).val.val = 3 := by decide
  have d : (u^2).val.val = 4 := by decide
  have e : (-u).val.val = 5 := by decide
  have f : (-1:U).val.val = 6 := by decide
  rw [six,a,b,c,d,e,f,map_one,negative φ sign,negative φ sign,sign,map_pow] at zero
  push_cast at zero
  linear_combination zero

theorem mixed {j : ℕ} (ev : Even j) (lo : 0 < j) (hi : j < 112)
    (zero : ∑ a : U, ι (partialSum 113 j (index 113 a)) * φ a = 0) :
    ι (partialSum 113 j 16) + ι (partialSum 113 j 32)*φ u -
      ι (partialSum 113 j 48)*(φ u)^2 = 0 := by
  have op := VariableOrbitRoomSafeReindex.opposite (p:=7) (q:=113) (by decide) ev lo hi
  obtain ⟨a,b,c,_,_,_⟩ := indices
  have d := op (-(u^2))
  rw [neg_neg,c] at d
  rw [six,op 1,op u,d,a,b,c,map_one,negative φ sign,negative φ sign,sign,map_pow,
    map_neg,map_neg,map_neg] at zero
  apply mul_left_cancel₀ (VariableOrbitRoomSafeMoment.two (K:=K) o113.out)
  linear_combination zero

#print axioms six
#print axioms indices
#print axioms legendre
#print axioms pure
#print axioms mixed

end
end Proofs.Beal.VariableOrbitTwinSevenRow
