module

public import Proofs.Beal.VariableOrbitRoomSafeFloor
import Mathlib.Tactic

/-! # Equal quadratic signs on adjacent labels -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeAdjacent
open Finset
set_option maxHeartbeats 1400000

variable {p q x y : ℕ} [Fact p.Prime]

theorem nz {n : ℕ} (hn : 0<n) (lt : n<p) : (n:ZMod p) ≠ 0 := by
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hn lt

theorem distinct (hx : x<p) (hy : y<p) (e : (x:ZMod p) = y) : x=y := by
  have h := congrArg ZMod.val e
  rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h

theorem inject (hx : 0<x) (hy : 0<y) (lt : x+y<p)
    (e : (x:ZMod p)^2 = (y:ZMod p)^2) : x=y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · exact distinct (by omega : x<p) (by omega) h
  exact False.elim (nz (by omega : 0<x+y) lt (by rw [Nat.cast_add,h,neg_add_cancel]))

noncomputable def edge (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (Icc 1 (p-2)).filter fun k => legendreSym p k = legendreSym p ((k+1:ℕ):ℤ)

def label (p : ℕ) [Fact p.Prime] (x : ℕ) : ℕ := (((x:ZMod p)^2-1)⁻¹).val

theorem label_inj : Set.InjOn (label p) (Icc 2 ((p-1)/2) : Finset ℕ) := by
  intro x hx y hy e
  obtain ⟨_,_⟩ := mem_Icc.mp hx
  obtain ⟨_,_⟩ := mem_Icc.mp hy
  unfold label at e
  have h := inv_injective (ZMod.val_injective _ e)
  exact inject (by omega) (by omega) (by omega : x+y<p) (sub_left_inj.mp h)

theorem good (hx : x ∈ Icc 2 ((p-1)/2)) : label p x ∈ edge p := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hx
  have n := nz (by omega : 0<x) (by omega : x<p)
  have d : (x:ZMod p)^2-1 ≠ 0 := by
    intro zero
    have h := inject (by omega : 0<x) (by decide : 0<1) (by omega : x+1<p)
      (by rw [Nat.cast_one,one_pow]; exact sub_eq_zero.mp zero)
    omega
  let k := label p x
  have pk : k<p := ZMod.val_lt _
  have a : (k:ZMod p)=((x:ZMod p)^2-1)⁻¹ := ZMod.natCast_zmod_val _
  have b : (k:ZMod p) ≠ 0 := by rw [a]; exact inv_ne_zero d
  have e : ((k+1:ℕ):ZMod p)=(k:ZMod p)*(x:ZMod p)^2 := by
    have b' : (k:ZMod p)*((x:ZMod p)^2-1) = 1 := by rw [a,inv_mul_cancel₀ d]
    rw [Nat.cast_add,Nat.cast_one]
    linear_combination -b'
  have kp : k≠0 := by intro z; exact b (by rw [z,Nat.cast_zero])
  have m : k+1≠p := by
    intro z
    exact (mul_ne_zero b (pow_ne_zero 2 n)) (by rw [←e,z,ZMod.natCast_self])
  change k ∈ edge p
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [legendreSym,legendreSym,Int.cast_natCast,Int.cast_natCast,e,map_mul,
    quadraticChar_sq_one' n,mul_one]

theorem many : (p-3)/2 ≤ (edge p).card := by
  have inc : (Icc 2 ((p-1)/2)).image (label p) ⊆ edge p := by
    intro a ha
    obtain ⟨x,h,rfl⟩ := mem_image.mp ha
    exact good h
  have := card_le_card inc
  rw [card_image_of_injOn label_inj,Nat.card_Icc] at this
  omega

#print axioms many

end Proofs.Beal.VariableOrbitRoomSafeAdjacent
