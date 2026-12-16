module

public import Proofs.Beal.VariableOrbitRoomSafeAdjacent
public import Proofs.Beal.VariableOrbitRoomEulerRoots
import Mathlib.Tactic

/-! # A distinct root of the same power equation from each equal-sign pair -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeRatio
open Finset VariableOrbitRoomSafeFloor VariableOrbitRoomSafeAdjacent
open VariableOrbitRoomEulerRoots (roots)
set_option maxHeartbeats 1400000

variable {p q k l j : ℕ} [Fact p.Prime] [Fact q.Prime]

def ratio (p q : ℕ) [Fact q.Prime] (k : ℕ) : ZMod q :=
  1 + (((mark p q k + 1:ℕ):ZMod q))⁻¹

theorem bounds (h : k ∈ edge p) : 1≤k ∧ k+1<p := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp h).1
  omega

theorem inj (le : p≤q) : Set.InjOn (ratio p q) (edge p) := by
  intro k hk l hl e
  have pp := (Fact.out : p.Prime).pos
  have pq := (Fact.out : q.Prime).pos
  have small (x : ℕ) (hx : x ∈ edge p) : mark p q x + 1 < q :=
    lt_of_le_of_lt (strict pp le (show x<x+1 by omega)) (below pq (bounds hx).2)
  have m := distinct (small _ hk) (small _ hl) (inv_injective (add_left_cancel
    (show 1 + (((mark p q k + 1:ℕ):ZMod q))⁻¹ =
      1 + (((mark p q l + 1:ℕ):ZMod q))⁻¹ from e)))
  rcases lt_trichotomy k l with lt|same|gt
  · have := strict pp le lt
    omega
  · exact same
  have := strict pp le gt
  omega

theorem power (le : p≤q) (lt : q<2*p) (c : ZMod q)
    (eq : ∀ k : ℕ, 1≤k → k<p → sample p q j k = (legendreSym p (k:ℤ):ZMod q)*c)
    (hk : k ∈ edge p) : ratio p q k ^ j = -1 := by
  have pp := (Fact.out : p.Prime).pos
  obtain ⟨lo,hi⟩ := bounds hk
  have same : sample p q j (k+1) = sample p q j k := by
    rw [eq _ (by omega) hi,eq _ lo (by omega),(mem_filter.mp hk).2]
  let x := ((mark p q k+1:ℕ):ZMod q)
  have nx : x ≠ 0 := nz (Nat.succ_pos _) (lt_of_le_of_lt
    (strict pp le (show k<k+1 by omega)) (below (Fact.out : q.Prime).pos hi))
  rcases step pp le lt k with e|e
  · rw [single j e] at same
    exact False.elim ((pow_ne_zero j nx) (add_left_cancel (same.trans (add_zero _).symm)))
  have mul : ratio p q k*x = ((mark p q k+2:ℕ):ZMod q) := by
    change (1+x⁻¹)*x = _
    rw [add_mul,one_mul,inv_mul_cancel₀ nx]
    exact (Nat.cast_succ _).symm
  rw [double j e,← mul,mul_pow] at same
  apply mul_right_cancel₀ (pow_ne_zero j nx)
  change sample p q j k + x^j + ratio p q k^j*x^j = _ at same
  linear_combination same

omit [Fact p.Prime] in
theorem count {S : Finset (ZMod q)} (jp : 0<j) (eq : ∀ y ∈ S, y^j = -1) :
    S.card ≤ Nat.gcd j (q-1) := by
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  have nx : x ≠ 0 := by
    intro z
    have a := eq x hx
    rw [z,zero_pow jp.ne'] at a
    exact (neg_ne_zero.mpr one_ne_zero) a.symm
  let f (y : ZMod q) := (y/x).val
  have h : S.image f ⊆ roots {j} q := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),j,mem_singleton_self _,?_⟩
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
    unfold f
    rw [ZMod.natCast_zmod_val,div_pow,eq y hy,eq x hx,div_self (neg_ne_zero.mpr one_ne_zero)]
  have injf : Function.Injective f := fun _ _ e =>
    (div_left_inj₀ nx).mp (ZMod.val_injective _ e)
  have := card_le_card h
  rwa [card_image_of_injective _ injf,VariableOrbitRoomEulerRoots.single
    (Fact.out : q.Prime) jp] at this

theorem lower (le : p≤q) (lt : q<2*p) (jp : 0<j) (c : ZMod q)
    (eq : ∀ k : ℕ, 1≤k → k<p → sample p q j k = (legendreSym p (k:ℤ):ZMod q)*c) :
    (p-3)/2 ≤ Nat.gcd j (q-1) := by
  refine many.trans ?_
  rw [← card_image_of_injOn (inj le)]
  apply count jp
  intro y hy
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
  exact power le lt c eq hk

#print axioms lower

end Proofs.Beal.VariableOrbitRoomSafeRatio
