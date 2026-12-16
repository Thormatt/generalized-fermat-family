module

public import Proofs.Beal.VariableOrbitSlopeClear
public import Proofs.Beal.VariableOrbitSlopeDifference
public import Proofs.Beal.VariableOrbitSlopeRanges
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # The first pole survives after clearing denominators -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopePole
open Polynomial Finset VariableOrbitSlopeClear VariableOrbitSlopeRanges
noncomputable section
set_option maxHeartbeats 1150000

variable {p q a d c : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q

omit hp in
theorem nz (lo : 0<a) (hi : a<q) : (a:Q)≠0 :=
  (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt lo hi)

theorem pole (lt : p<q) (pos : 0<d) (short : d≤q)
    {f : ℕ → Q} (base : f 0≠0) : poly p d f ≠ 0 := by
  intro bad
  have e := read p d f 0
  rw [bad,eval_zero,sum_eq_single_of_mem 0 (mem_range.mpr pos)] at e
  · apply (mul_ne_zero base ?_) e.symm
    apply prod_ne_zero_iff.mpr
    intro b hb
    obtain ⟨nb,bb⟩ := mem_erase.mp hb
    rw [zero_add,Nat.cast_mul]
    exact mul_ne_zero (nz hp.out.pos lt) (nz (Nat.pos_of_ne_zero nb)
      ((mem_range.mp bb).trans_le short))
  intro r _ nr
  rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm nr,mem_range.mpr pos⟩)
    (by simp),mul_zero]

theorem force (lt : p<q) (w : Window p q a d c)
    {f g : ℕ → Q} {z : Q} (base : f 0≠0) (nonzero : z≠0)
    (eq : ∀ i : ℕ, a ≤ i → i < a+2*d →
      z^i * (poly p d f).eval (i:Q) = (poly p d g).eval (i:Q)) : z=1 := by
  have edge := w.last
  by_contra ne
  apply pole lt w.width (by omega : d≤q) base
  refine VariableOrbitSlopeDifference.separate (a:=a) (m:=d) nonzero ne
    (small p w.width f) (fun _ => small p w.width g) ?_ ?_
  · intro x y e
    have h := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (by omega : a+x.val<q),
      ZMod.val_natCast_of_lt (by omega : a+y.val<q)] at h
    exact Fin.ext (by omega)
  intro i hi hs
  exact eq i hi (by omega)

#print axioms pole
#print axioms force

end
end Proofs.Beal.VariableOrbitSlopePole
