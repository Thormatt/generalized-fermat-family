module

public import Proofs.Beal.VariableOrbitProgressionTwist
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # Folding the interval moments into the real multiplicative quotient -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionWindow
open Finset VariableOrbitSafeIntervals VariableOrbitProgressionTwist
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (large : q < p) (cls : (p:ZMod q)= -1)
    (odd : Odd q) {g : ZMod q} (hg : IsPrimitiveRoot g (q-1))
local notation "P" => ZMod p
local notation "Q" => ZMod q

include cls in
theorem complement (i : Pˣ) : ((-i:Pˣ):P).val%q=q-1-(i:P).val%q := by
  let _ : NeZero (i:P) := ⟨i.ne_zero⟩
  rw [Units.val_neg,ZMod.val_neg_of_ne_zero (i:P)]
  have left : (((p-(i:P).val:ℕ)):Q) = ((q-1-(i:P).val%q:ℕ):Q) := by
    rw [Nat.cast_sub (i:P).val_lt.le,Nat.cast_sub
      (Nat.le_sub_one_of_lt (Nat.mod_lt (i:P).val hq.out.pos)),Nat.cast_sub hq.out.one_le,
      ZMod.natCast_mod,ZMod.natCast_self,cls,Nat.cast_one]
    ring
  exact Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp left)
    (Nat.mod_eq_of_lt (by have := hq.out.pos; omega))

include safe ro large cls odd in
theorem symmetry (k : ℕ) (le : k ≤ q) : (window q p (q-k):Q) = window q p k := by
  apply neg_injective
  rw [←reflected safe ro large (gt odd) cls,←upper safe ro large cls odd]
  refine sum_congr rfl fun i _ => ?_
  rw [complement cls]
  have pos := hq.out.pos
  have low := Nat.mod_lt (i:P).val pos
  simp only [show q-1-(i:P).val%q < q-k ↔ k ≤ (i:P).val%q by omega]

include hg in
theorem powers (p : ℕ) [Fact p.Prime] (e : ℕ) :
    moment p q e = ∑ i ∈ range (q-1), (g^i)^e * window q p (g^i).val := by
  let f (i : ℕ) := (g^i).val
  have inj : Set.InjOn f (range (q-1) : Set ℕ) := fun i hi j hj h =>
    hg.pow_inj (mem_range.mp hi) (mem_range.mp hj) (ZMod.val_injective q h)
  have full : (range (q-1)).image f = Ico 1 q := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_Ico.mpr ⟨ZMod.val_pos.mpr (pow_ne_zero _ (hg.ne_zero (by
        have := hq.out.one_lt
        omega))),(g^i).val_lt⟩
    rw [Nat.card_Ico,card_image_of_injOn inj,card_range]
  rw [moment,←full,sum_image inj]
  simp only [f,ZMod.natCast_zmod_val]

include safe ro large cls odd hg in
theorem fold (j : ℕ) :
    moment p q (2*j) =
    2*∑ i ∈ range ((q-1)/2), (g^i)^(2*j) * window q p (g^i).val := by
  obtain ⟨m,hm⟩ := odd
  have split : q-1=m+m := by omega
  have half : (q-1)/2=m := by omega
  have pos : 0 < q-1 := Nat.sub_pos_of_lt hq.out.one_lt
  have neg : g^m= -1 := (IsPrimitiveRoot.pow pos hg
    (show q-1=m*2 by omega)).eq_neg_one_of_two_right
  rw [powers hg,half,split,sum_range_add,two_mul (∑ i ∈ range m, (g^i)^(2*j) * window q p (g^i).val),
    add_right_inj]
  refine sum_congr rfl fun i _ => ?_
  have nz : (g^i)≠0 := pow_ne_zero i (hg.ne_zero pos.ne')
  let _ : NeZero (g^i) := ⟨nz⟩
  rw [pow_add,neg,neg_one_mul,ZMod.val_neg_of_ne_zero (g^i),
    symmetry safe ro large cls (show Odd q from ⟨m,hm⟩) _ (g^i).val_lt.le]
  simp only [pow_mul,neg_sq]

#print axioms symmetry
#print axioms powers
#print axioms fold
end
end Proofs.Beal.VariableOrbitProgressionWindow
