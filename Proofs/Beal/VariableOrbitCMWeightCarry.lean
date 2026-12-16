module

public import Proofs.Beal.VariableOrbitCMWeightCompare
public import Proofs.Beal.VariableOrbitGeneralTwist
import Mathlib.Tactic

/-! # Exact carry for the two coordinates of a mixed Legendre sum -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMWeightCarry
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open Finset
open VariableAwayFields (Range)
open VariableOrbitCMFloor (t)
open VariableOrbitCMWeightSum (total)
open VariableOrbitCMWeightFiber (W weight value crt sum_zero)
open VariableOrbitCMTeich (lift)
open VariableOrbitCompositeProjection (pair spec)
open VariableOrbitUniversalCut (label scale)
open VariableOrbitGeneralIntervals (index)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "R" => ZMod (q^2)
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ

/-- The multiple of q in the a-fiber, divided by q. -/
def left (q : ℕ) [Fact q.Prime] (a : U) : ℕ :=
  (a.val.val + p * index q a) / q

/-- The upper integer roundoff of p times b divided by q. -/
def right (p : ℕ) (b : V) : ℕ :=
  (p * b.val.val + (-(p:Q)*(b:Q)).val) / q

variable (ne : p≠q)

include ne in
theorem left_mul (a : U) :
    q * left q a = a.val.val + p * index q a := by
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_eq_zero_iff]
  rw [index,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,
    VariableOrbitUniversalCut.recover ne,add_neg_cancel]

theorem right_mul (p : ℕ) (b : V) :
    q * right p b = p * b.val.val + (-(p:Q)*(b:Q)).val := by
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_eq_zero_iff]
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    neg_mul,add_neg_cancel]

theorem floor_add (a : U) (b : V) :
    (pair ne (a,scale ne*b)).val.val / q + right p b =
      left q a + (if b.val.val ≤ index q a then 0 else p) := by
  let n := (pair ne (a,scale ne*b)).val.val
  have res : n%q = (-(p:Q)*(b:Q)).val := by
    have eq := (spec ne a (scale ne*b)).2
    rw [Units.val_mul,show (scale ne:Q)= -(p:Q) from rfl] at eq
    exact (ZMod.val_natCast _ _).symm.trans (congrArg ZMod.val eq)
  have e : n + p*b.val.val =
      a.val.val + p*index q a + p * (if b.val.val ≤ index q a then 0 else q) := by
    rw [show n = _ from VariableOrbitUniversalCut.rep ne a b,add_assoc,←mul_add,
      VariableOrbitProgressionCut.carry,mul_add,←add_assoc]
    rfl
  have qr := Nat.mod_add_div n q
  rw [res] at qr
  change n/q + right p b = _
  apply Nat.eq_of_mul_eq_mul_left hq.out.pos
  rw [mul_add,right_mul,mul_add,left_mul ne]
  split_ifs at e ⊢ <;> first | omega | rw [mul_comm q p]; omega

theorem carry (a : U) (b : V) :
    t q (pair ne (a,scale ne*b)) = ((left q a:ℤ)+p) - right p b -
      (if b.val.val ≤ index q a then (p:ℤ) else 0) := by
  have eq := floor_add ne a b
  unfold t
  split_ifs at eq ⊢ <;> omega

theorem interval {m : ℕ} (lt : m<q) (j : ℕ) :
    (∑ b : V, if b.val.val ≤ m then (lift q b:R)^j else 0) =
      ∑ k ∈ Ico 1 (m+1), (k:R)^(q*j) := by
  rw [←sum_filter]
  apply sum_bij (fun (b : V) _ => (b:Q).val)
  · intro i hi
    exact mem_Ico.mpr ⟨ZMod.val_pos.mpr i.ne_zero,Nat.lt_succ_of_le (mem_filter.mp hi).2⟩
  · intro i _ j _ eq
    exact Units.ext (ZMod.val_injective q eq)
  · intro k hk
    obtain ⟨pos,le⟩ := mem_Ico.mp hk
    have low : k<q := by omega
    have nz : (k:Q)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt pos low
    refine ⟨Units.mk0 (k:Q) nz,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩ <;>
      rw [show ((Units.mk0 (k:Q) nz:V):Q)=(k:Q) from rfl,ZMod.val_natCast_of_lt low]
    omega
  intro b _
  rw [VariableOrbitCMTeich.formula,pow_mul]


#print axioms carry
#print axioms interval

end
end Proofs.Beal.VariableOrbitCMWeightCarry
