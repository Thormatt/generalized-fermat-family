module

public import Proofs.Beal.VariableOrbitReverseParity
import Mathlib.Tactic

/-! # The two signed halves of a full odd-order orbit give an odd axis numerator -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseOrbit
open Finset VariableOrbitJacobiAxisNumerator
noncomputable section
set_option maxHeartbeats 1100000

variable {p d s : ℕ} [hp : Fact p.Prime]
local notation "P" => ZMod p

/-- Signed inverse powers enumerate the nonzero residues once. -/
theorem pair {a : P} (size : 2*d = p-1) (o : Odd d) (ord : orderOf a = d)
    {R : Type*} [AddCommMonoid R] (f : P → R) (hz : f 0 = 0) :
    ∑ j ∈ range d, (f (1/a^j) + f (-(1/a^j))) = ∑ x, f x := by
  have big : 2 < p := by have := o.pos; omega
  have two : (2:P) ≠ 0 := by
    have n : ((2 : ℕ) : P) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) big
    simpa using n
  have root := IsPrimitiveRoot.iff_orderOf.mpr ord
  let u (i : ℕ) := 1/a^i
  let v (i : ℕ) := -u i
  have power (i : ℕ) : (u i)^d = 1 := by
    dsimp only [u]
    rw [div_pow, pow_right_comm, root.pow_eq_one, one_pow, one_pow, div_one]
  have nz (i : ℕ) : u i ≠ 0 := by
    intro eq
    have h := power i
    rw [eq, zero_pow o.pos.ne'] at h
    exact zero_ne_one h
  have iu : Set.InjOn u (range d) := by
    intro i hi j hj eq
    simp only [u, one_div, inv_inj] at eq
    exact root.pow_inj (mem_range.mp hi) (mem_range.mp hj) eq
  have iv : Set.InjOn v (range d) :=
    fun _ hi _ hj eq => iu hi hj (neg_injective eq)
  let U := (range d).image u
  let V := (range d).image v
  have dis : Disjoint U V := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, eq⟩ := mem_image.mp hy
    have neg : (-u j)^d = (u i)^d := congrArg (fun x : P => x^d) eq
    rw [o.neg_pow, power, power] at neg
    have h := add_neg_cancel (1:P)
    rw [neg, one_add_one_eq_two] at h
    exact two h
  have cover : U ∪ V = (univ : Finset P).erase 0 := by
    apply eq_of_subset_of_card_le
    · intro x hx
      apply mem_erase.mpr
      refine ⟨?_,mem_univ x⟩
      rcases mem_union.mp hx with h|h
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h
        exact nz i
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h
        exact neg_ne_zero.mpr (nz i)
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, card_union_of_disjoint dis,
      card_image_of_injOn iu, card_image_of_injOn iv, card_range]
    omega
  change ∑ j ∈ range d, (f (u j) + f (v j)) = _
  rw [sum_add_distrib, ← sum_image iu, ← sum_image iv, ← sum_union dis, cover]
  exact sum_subset (erase_subset _ _) fun x hx he =>
    (show x = 0 from by by_contra e; exact he (mem_erase.mpr ⟨e,hx⟩)) ▸ hz

theorem odd {a : P} (size : 2*d = p-1) (o : Odd d) (ord : orderOf a = d)
    (lt : s < p) (mod : s%4 = 2) (cls : a = -(s:P)) : Odd (numerator d a 1) := by
  have op : Odd p := hp.out.odd_of_ne_two (by have := o.pos; omega)
  have ns : (s:P) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) lt
  have val : a.val = p-s := by
    have : NeZero (s:P) := ⟨ns⟩
    rw [cls, ZMod.val_neg_of_ne_zero _, ZMod.val_natCast_of_lt lt]
  let f (x : P) : ZMod 2 := (piece s x.val : ZMod 2)
  have hz : f 0 = 0 := by
    dsimp only [f]
    rw [ZMod.val_zero, VariableOrbitReverseParity.at_zero mod]
  rw [← ZMod.intCast_eq_one_iff_odd, numerator, Int.cast_sum, val]
  simp_rw [VariableOrbitReverseParity.reduce op lt mod]
  exact (pair size o ord f hz).trans (VariableOrbitReverseParity.total lt mod)

theorem nonzero {a : P} (size : 2*d = p-1) (o : Odd d) (ord : orderOf a = d)
    (lt : s < p) (mod : s%4 = 2) (cls : a = -(s:P)) : numerator d a 1 ≠ 0 := by
  have h := odd size o ord lt mod cls
  rw [Int.odd_iff] at h
  omega

#print axioms pair
#print axioms odd
#print axioms nonzero
end
end Proofs.Beal.VariableOrbitReverseOrbit
