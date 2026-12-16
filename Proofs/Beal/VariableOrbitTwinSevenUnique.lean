module

public import Proofs.Beal.VariableOrbitTwinSevenCubic
public import Proofs.Beal.VariableOrbitTwinSevenMoments
import Mathlib.Tactic

/-! # Uniqueness of the mixed zero over every field of characteristic 113 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinSevenUnique
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 7800

open Finset
open VariableOrbitTwinSevenRow (u o113 third pure mixed negative legendre)
open scoped VariableOrbitTwinSevenRow
open VariableAwayFields (Range)
open VariableOrbitCMKernel (kernel)
open VariableOrbitRoomSafeSplit (value)
open VariableOrbitCompositeProjection (pair spec)
open VariableOrbitCMLineQuadratic (lift)

local notation "P" => (ZMod 7)ˣ
local notation "Q" => ZMod 113
local notation "U" => (ZMod (7*113))ˣ

variable {K : Type*} [Field K] [CharP K 113]
local notation "ι" => ZMod.castHom (dvd_refl 113) K

omit [CharP K 113] in
theorem quadratic (φ : P →* K) (sg : φ (-1) = -1) (fix : φ u = 1) (a : P) :
    φ a = (legendreSym 7 (a.val.val:ℤ):K) := by
  have m := mem_univ a
  rw [VariableOrbitTwinSevenRow.all] at m
  simp only [mem_insert,mem_singleton] at m
  rw [legendre]
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first | rw [ite_eq_left (by decide +kernel)] | rw [ite_eq_right (by decide +kernel)]
    simp only [negative φ sg,map_pow,map_one,fix,one_pow,Int.cast_one,Int.cast_neg]

variable (h : Range 7 113) (η : U →* K)

theorem shape (zero : value η (kernel h) = 0) :
    let φ := η.comp (lift h)
    φ u = 1 ∧ φ (-1) = -1 ∧ ∀ a : P, ∀ b : Qˣ,
      η (pair h.ne.symm (a,b)) = φ a * ι (b:Q)^64 := by
  obtain ⟨sg,van,j,ev,hi,eq⟩ := VariableOrbitRoomSafeWeight.data h η o113.out zero
  let φ := η.comp (lift h)
  have unit := VariableOrbitRoomSafeBase.unit (K:=K) (q:=113)
  have lo : 0 < j := by
    by_contra! no
    have e : j=0 := by omega
    simp only [e,pow_zero,mul_one] at eq
    rw [VariableOrbitRoomSafePure.evaluate h η φ eq] at van
    exact VariableOrbitTwinSevenCubic.base (third φ)
      (pure φ sg ((mul_eq_zero.mp van).resolve_left unit))
  rw [VariableOrbitRoomSafeMixed.mixed h η φ eq lo hi] at van
  have moments := VariableOrbitRoomSafeCarry.vanish h η φ eq lo hi sg o113.out
    ((mul_eq_zero.mp van).resolve_left unit)
  have hit := mixed φ sg ev lo hi moments
  obtain ⟨never,only⟩ := VariableOrbitTwinSevenMoments.certify ev lo hi
  obtain ⟨fix,quad⟩ := VariableOrbitTwinSevenCubic.force (third φ) hit never
  rw [only quad] at eq
  exact ⟨fix,sg,eq⟩

theorem formula (zero : value η (kernel h) = 0) (x : U) :
    η x = (legendreSym 7 (x.val.val:ℤ):K) * (x.val.val:K)^64 := by
  obtain ⟨fix,sg,e⟩ := shape h η zero
  obtain ⟨⟨a,b⟩,rfl⟩ := (pair h.ne.symm).surjective x
  have leg : legendreSym 7 ((pair h.ne.symm (a,b)).val.val:ℤ) =
      legendreSym 7 (a.val.val:ℤ) := by
    rw [legendreSym,legendreSym,Int.cast_natCast,Int.cast_natCast,
      (spec h.ne.symm a b).1,ZMod.natCast_zmod_val]
  rw [e,quadratic _ sg fix,leg,←map_natCast (ι),(spec h.ne.symm a b).2]

#print axioms quadratic
#print axioms shape
#print axioms formula

end
end Proofs.Beal.VariableOrbitTwinSevenUnique
