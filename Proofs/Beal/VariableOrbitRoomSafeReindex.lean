module

public import Proofs.Beal.VariableOrbitRoomSafeShape
public import Proofs.Beal.VariableOrbitRoomSafeSamples
public import Proofs.Beal.VariableOrbitGeneralParity
import Mathlib.Tactic

/-! # Reindexing the mixed row by the consecutive multiples of q -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeReindex
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Finset
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitRoomSafeFloor (mark mark_eq sample)
open VariableOrbitUniversalCut (label prime_ne)
open VariableOrbitUniversalRows (partialSum)
open VariableOrbitGeneralIntervals (index bound)

variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ

theorem at_multiple (ne : p≠q) {k : ℕ} (pos : 1 ≤ k) (lt : k < p) (j : ℕ) :
    ∃ u : U, (u:P) = (k:P)*q ∧
      sample p q j k = partialSum q j (label p q (u:P).val).val ∧
      legendreSym p ((u:P).val:ℤ) = legendreSym p (k:ℤ)*legendreSym p (q:ℤ) := by
  have nz : (k:P) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt pos lt
  let u := Units.mk0 ((k:P)*q) (mul_ne_zero nz (prime_ne ne.symm))
  have eq : (u:P) = (k:P)*q := rfl
  refine ⟨u,eq,?_,?_⟩
  · have e := mark_eq ne u eq lt
    rw [neg_div,div_eq_inv_mul,←neg_mul] at e
    rw [sample,partialSum,Ico_add_one_right_eq_Icc,label,←e]
    rfl
  rw [←legendreSym.mul,legendreSym,legendreSym,Int.cast_mul,Int.cast_natCast,
    Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,eq]

theorem opposite (ne : p≠q) {j : ℕ} (ev : Even j) (lo : 0<j) (hi : j<q-1) (i : U) :
    partialSum q j (index q (-i)) = -partialSum q j (index q i) := by
  rw [eq_neg_iff_add_eq_zero,partialSum,partialSum,
    ←VariableOrbitProgressionSum.opposite (bound _) ev,
    ←VariableOrbitProgressionSum.one (bound _) j,←sum_add_distrib]
  suffices k : ∀ b : V,
      (if ((-b:V):Q).val ≤ index q (-i) then (b:Q)^j else 0) +
      (if (b:Q).val ≤ index q i then (b:Q)^j else 0) = (b:Q)^j by
    rw [sum_congr rfl (fun b _ => k b),FiniteField.sum_pow_units,ZMod.card,
      ite_eq_right (Nat.not_dvd_of_pos_of_lt lo hi)]
  intro b
  let _ : NeZero (b:Q) := ⟨b.ne_zero⟩
  have c := VariableOrbitGeneralParity.complement ne i
  have y := (b:Q).val_lt
  rw [Units.val_neg,ZMod.val_neg_of_ne_zero _]
  split_ifs <;> first | omega | simp

theorem mixed (a : Preliminary p q) (safe : p = 2*r+1)
    (ord : orderOf (q:ZMod r) = r-1) (lt : q<2*p)
    (gcd : Nat.gcd (p-1) (q-1) = 2)
    {K : Type*} [Field K] [CharP K q] (χ : U →* K)
    (sign : χ (-1) = -1) (big : ∃ i, χ i ^ 2 ≠ 1)
    (j : ℕ) (ev : Even j) (lo : 0 < j) (hi : j < q-1) :
    ∑ i : U, ZMod.castHom (dvd_refl q) K
      (partialSum q j (label p q (i:P).val).val) * χ i ≠ 0 := by
  intro zero
  let f := fun i : U => partialSum q j (label p q (i:P).val).val
  have shape := VariableOrbitRoomSafeShape.odd_row a safe ord χ (ZMod.castHom (dvd_refl q) K)
    f big zero sign (opposite a.h.ne.symm ev lo hi)
  apply VariableOrbitRoomSafeSamples.mixed a.big a.large lt gcd lo ((legendreSym p (q:ℤ):Q)*f 1)
  intro k pos small
  obtain ⟨u,_,eq,ls⟩ := at_multiple a.h.ne.symm pos small j
  rw [eq]
  change f u = _
  rw [shape,ls,Int.cast_mul,mul_assoc]

#print axioms at_multiple
#print axioms opposite
#print axioms mixed

end
end Proofs.Beal.VariableOrbitRoomSafeReindex
