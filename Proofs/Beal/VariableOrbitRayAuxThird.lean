module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Radical.Basic
import Mathlib.Tactic

/-! # A defect of degree at most two at seven gives a cubic shift -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxThird
open Polynomial Finset UniqueFactorizationMonoid
noncomputable section
set_option maxHeartbeats 150000

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "F" => ZMod 7
variable {h : ℕ} {g f : (ZMod 7)[X]}

/-- An irreducible factor of degree one or two splits over the field of
order 49. The odd part of its multiplicative group has order three. -/
theorem factor (odd : Odd h) (irr : Irreducible g)
    (dv : g ∣ X^h-1) (small : g.natDegree ≤ 2) : g ∣ X^3-1 := by
  have divides : g.natDegree ∣ 2 := by
    have lo := irr.natDegree_pos
    rcases (show g.natDegree = 1 ∨ g.natDegree = 2 by omega) with e|e <;> simp [e]
  have a := irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp divides
  rw [Nat.card_eq_fintype_card,ZMod.card] at a
  let : Fact (Irreducible g) := ⟨irr⟩
  rw [←AdjoinRoot.mk_eq_zero,map_sub,map_pow,map_one,sub_eq_zero] at dv ⊢
  rw [←AdjoinRoot.mk_eq_zero,map_sub,map_pow,sub_eq_zero] at a
  have nz : AdjoinRoot.mk g X ≠ 0 := by
    intro z
    rw [z,zero_pow odd.pos.ne'] at dv
    exact zero_ne_one dv
  have u : AdjoinRoot.mk g X ^ 48 = 1 := by
    apply mul_right_cancel₀ nz
    rw [one_mul,←pow_succ]
    exact a
  apply orderOf_dvd_iff_pow_eq_one.mp
  have o := orderOf_dvd_of_pow_eq_one dv
  have c := (odd.coprime_two_right.of_dvd_left o).pow_right 4
  apply c.dvd_of_dvd_mul_left
  exact orderOf_dvd_of_pow_eq_one u

theorem squarefree (cop : ¬7 ∣ h) : Squarefree ((X:F[X])^h-1) := by
  have nh : (h:F) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr cop
  simpa only [C_1] using (separable_X_pow_sub_C 1 nh one_ne_zero).squarefree

theorem low (odd : Odd h) (cop : ¬7 ∣ h) (dv : g ∣ X^h-1)
    (small : g.natDegree ≤ 2) : g ∣ X^3-1 := by
  have sf := (squarefree cop).squarefree_of_dvd dv
  have ne : (X:F[X])^3-1 ≠ 0 := by
    simpa using X_pow_sub_C_ne_zero (by decide : 0<3) (1:F)
  apply (sf.isRadical.dvd_radical sf.ne_zero).trans
  rw [radical_dvd_iff_primeFactors_subset ne]
  intro t ht
  rw [mem_primeFactors,mem_normalizedFactors_iff' sf.ne_zero] at ht
  rw [mem_primeFactors,mem_normalizedFactors_iff' ne]
  exact ⟨ht.1,ht.2.1,factor odd ht.1 (ht.2.2.trans dv)
    ((natDegree_le_of_dvd ht.2.2 sf.ne_zero).trans small)⟩

theorem divides (odd : Odd h) (cop : ¬7 ∣ h)
    (dv : g ∣ ∑ i ∈ range h, X^i) (small : g.natDegree ≤ 2) :
    g ∣ X^3-1 := by
  apply low odd cop _ small
  rw [← geom_sum_mul]
  exact dvd_mul_of_dvd_left dv _

theorem third (odd : Odd h) (cop : ¬7 ∣ h)
    (small : (GCDMonoid.gcd (∑ i ∈ range h, X^i) f).natDegree ≤ 2) :
    GCDMonoid.gcd (∑ i ∈ range h, X^i) f ∣ X^3-1 :=
  divides odd cop (gcd_dvd_left _ _) small

/-- Multiplying the defect by X−1 to include constants still gives
a divisor of X³−1. Thus the full recurrence has period dividing three. -/
theorem period (odd : Odd h) (cop : ¬7 ∣ h)
    (small : (GCDMonoid.gcd (∑ i ∈ range h, X^i) f).natDegree ≤ 2) :
    GCDMonoid.gcd (∑ i ∈ range h, X^i) f * (X-1) ∣ X^3-1 := by
  have sf := squarefree cop
  rw [←geom_sum_mul] at sf
  refine ((IsRelPrime.of_squarefree_mul sf).of_dvd_left (gcd_dvd_left _ f)).mul_dvd
    (third odd cop small) ?_
  rw [←geom_sum_mul]
  exact dvd_mul_left _ _

#print axioms factor
#print axioms divides
#print axioms third
#print axioms period

end
end Proofs.Beal.VariableOrbitRayAuxThird
