module

public import Proofs.Beal.VariableOrbitRayOrbitSum
import Mathlib.Tactic

/-! # A nonzero coefficient in odd residue degree

In a nontrivial Frobenius orbit the sum of least positive representatives
is p times an integer r with 0 ≤ r < d. Hence the coefficient at one is
p times the odd integer 2r−d. The strict bound d<q rules out reduction to zero.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOddTrace
open Finset VariableOrbitRayOrbitSum
open VariableOrbitRayFourier (residue oddPart)
noncomputable section
set_option maxHeartbeats 850000

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q

private theorem strict {r : ℕ} (odd : Odd d) (short : d<q) (small : r<d) :
    2*(r:Q) ≠ (d:Q) := by
  intro eq
  have e : ((2*r:ℕ):Q)=(d:Q) := by simpa using eq
  have h := congrArg ZMod.val e
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt short] at h
  obtain ⟨u,eu⟩ := odd
  by_cases n : 2*r<q
  · rw [Nat.mod_eq_of_lt n] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : q≤2*r), Nat.mod_eq_of_lt (by omega : 2*r-q<q)] at h
    omega

theorem weight {x : P} (n : x≠0) : oddPart q x = 2*(x.val:Q)-p := by
  have : NeZero x := ⟨n⟩
  rw [oddPart,residue,residue,ZMod.val_neg_of_ne_zero x,Nat.cast_sub x.val_lt.le]
  ring

theorem coefficient (large : 2<p) (lt : p<q) (odd : Odd d) (short : d<q)
    (fixed : (q:P)^d=1) : orbit q d (1:P)≠0 := by
  by_cases v : (q:P)=1
  · simp only [orbit,v,one_pow,div_one,sum_const,card_range,nsmul_eq_mul]
    exact mul_ne_zero ((ZMod.natCast_eq_zero_iff _ _).not.mpr
      (Nat.not_dvd_of_pos_of_lt odd.pos short)) (VariableOrbitRayObstruction.odd_ne large lt)
  let a := (q:P)⁻¹
  have an : a ≠ 0 := inv_ne_zero (away lt)
  have non : a ≠ 1 := inv_ne_one.mpr v
  have s : ∑ h ∈ range d, a^h=0 :=
    (mul_eq_zero.mp ((mul_geom_sum a d).trans (sub_eq_zero.mpr
      (by rw [show a=(q:P)⁻¹ from rfl,inv_pow,fixed,inv_one])))).resolve_left (sub_ne_zero.mpr non)
  let N := ∑ h ∈ range d, (a^h).val
  have div : p ∣ N := by
    rw [←ZMod.natCast_eq_zero_iff]
    simpa only [N,Nat.cast_sum,ZMod.natCast_zmod_val] using s
  have bound : N < p*d := by
    calc
      N < ∑ _h ∈ range d, p :=
        sum_lt_sum_of_nonempty (nonempty_range_iff.mpr odd.pos.ne')
          (fun h _ => (a^h).val_lt)
      _ = p*d := by simp [Nat.mul_comm]
  obtain ⟨r,er⟩ := div
  have hr : r<d := lt_of_mul_lt_mul_left' (er ▸ bound)
  have e : orbit q d (1:P) = (p:Q)*(2*r-d) := by
    have eq (h : ℕ) : oddPart q (1/(q:P)^h)=2*((a^h).val:Q)-p := by
      rw [one_div,←inv_pow]
      exact weight (pow_ne_zero _ an)
    simp only [orbit,eq,sum_sub_distrib,←mul_sum,←Nat.cast_sum,sum_const,card_range,
      nsmul_eq_mul]
    rw [show (∑ h ∈ range d, (a^h).val)=p*r from er]
    simp only [Nat.cast_mul,Nat.cast_id]
    ring
  rw [e]
  exact mul_ne_zero ((ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt hp.out.pos lt)) (sub_ne_zero.mpr (strict odd short hr))

variable {K : Type*} [Field K] [Finite K] [Algebra (ZMod q) K] {w : K}

theorem fixed (hw : IsPrimitiveRoot w p) :
    (q:P)^(Module.finrank Q K)=1 := by
  have card : Nat.card K=q^Module.finrank Q K := by
    rw [Module.natCard_eq_pow_finrank (K:=Q),Nat.card_zmod]
  have e : w^(q^Module.finrank Q K)=w := by
    let _ := Fintype.ofFinite K
    rw [←card,Nat.card_eq_fintype_card,FiniteField.pow_card]
  have h := hw.pow_inj (Nat.mod_lt (q^Module.finrank Q K) hp.out.pos) hp.out.one_lt
    ((pow_eq_pow_mod _ hw.pow_eq_one).symm.trans (e.trans (pow_one w).symm))
  apply ZMod.val_injective p
  rw [←Nat.cast_pow,ZMod.val_natCast,h,ZMod.val_one]

#print axioms coefficient
#print axioms fixed
end
end Proofs.Beal.VariableOrbitRayOddTrace
