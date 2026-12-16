module

public import Proofs.Beal.VariableOrbitOddMomentRange
public import Proofs.Beal.VariableOrbitOddMomentRepeat
import Mathlib.Tactic

/-! # The change of one complete period in the long grid parameter -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentFull
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentGrid VariableOrbitOddMomentRange
open VariableOrbitOddMomentRepeat (cell cell_mod)
variable {q : ℕ}


theorem edge_shift (pos : 0<q) (h H D : ℕ) :
    edge q (H+q*D) h = edge q H h+h*D := by
  have e : h*(H+q*D)+q-1 = h*H+q-1+q*(h*D) := by
    rw [Nat.add_sub_assoc (show 1≤q from pos),Nat.add_sub_assoc (show 1≤q from pos)]
    ring
  rw [edge,e,Nat.add_mul_div_left _ _ pos,edge]

theorem extend {R : Type*} [AddCommMonoid R] {D : ℕ} (f : ℕ → R)
    (period : ∀ i j : ℕ, i ≡ j [MOD D] → f i=f j) (k n : ℕ) :
    ∑ i ∈ range (n+k*D), f i = (∑ i ∈ range n, f i) + k • ∑ i ∈ range D, f i := by
  have trans (h t : ℕ) : ∑ i ∈ range (h*D+t), f i =
      (∑ i ∈ range (h*D), f i) + ∑ i ∈ range t, f i := by
    rw [sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    apply period
    simp [Nat.ModEq]
  have full (h : ℕ) : ∑ i ∈ range (h*D), f i = h • ∑ i ∈ range D, f i := by
    induction h with
    | zero => simp
    | succ h ih => rw [Nat.succ_mul,trans,ih,add_smul,one_smul]
  rw [add_comm n,trans,full,add_comm]

theorem band_shift {R : Type*} [AddCommGroup R] {D : ℕ} (f : ℕ → R)
    (period : ∀ i j : ℕ, i ≡ j [MOD D] → f i=f j) (pos : 0<q) (H h : ℕ) :
    ∑ b ∈ Ico (edge q (H+q*D) h) (edge q (H+q*D) (h+1)), f b =
    (∑ b ∈ Ico (edge q H h) (edge q H (h+1)), f b) + ∑ b ∈ range D, f b := by
  rw [sum_Ico_eq_sub _ (mono pos _ _),sum_Ico_eq_sub _ (mono pos _ _),
    edge_shift pos,edge_shift pos,extend f period,extend f period,add_smul,one_smul]
  abel

theorem shift (pos : 1<q) (P : ℕ → ZMod q) (s e : Bool) (A H a m : ℕ) :
    tower q P s e A (H+q*(m*(q-1))) a m = tower q P s e A H a m + block q P s e A a m := by
  rw [tower,tower,block,←sum_add_distrib]
  refine sum_congr rfl fun h hh => ?_
  have per (i j : ℕ) (eij : i ≡ j [MOD m*(q-1)]) :
      cell q P s e A a m h i = cell q P s e A a m h j :=
    cell_mod pos P s e (mem_range.mp hh) (Nat.ModEq.refl _) (Nat.ModEq.refl _) eij
  exact band_shift _ per (by omega : 0<q) H h

#print axioms shift

end
end Proofs.Beal.VariableOrbitOddMomentFull
