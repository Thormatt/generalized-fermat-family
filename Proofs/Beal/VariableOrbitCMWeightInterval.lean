module

public import Proofs.Beal.VariableOrbitCMWeightCarry
import Mathlib.Tactic

/-! # Positive weights as a single Legendre sum of initial intervals -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMWeightInterval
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

open VariableOrbitCMWeightCarry (left right carry interval)
variable (h : Range p q) {j : ℕ}

def block (q j n : ℕ) : ZMod (q^2) :=
  ∑ k ∈ Ico 1 (n+1), (k:ZMod (q^2))^(q*j)

def short (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (j : ℕ) : ZMod (q^2) :=
  ∑ a : (ZMod p)ˣ, (legendreSym p (a.val.val:ℤ):ZMod (q^2)) * block q j (index q a)

omit hq in
theorem vanish (three : p%4=3) :
    (∑ a : U, (legendreSym p (a.val.val:ℤ):R)) = 0 := by
  have raw : (∑ a : U, legendreSym p (a.val.val:ℤ)) = ∑ a : P, quadraticChar P a := by
    apply Fintype.sum_of_injective (fun a : U => (a:P)) Units.val_injective
    · intro a out
      have ha : a = 0 := by
        by_contra ne
        exact out ⟨Units.mk0 a ne,rfl⟩
      rw [ha,MulChar.map_zero]
    · intro a
      rw [legendreSym,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [← Int.cast_sum,raw,quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n];omega),
    Int.cast_zero]

def correction (p q j : ℕ) [Fact q.Prime] : ZMod (q^2) :=
  ∑ b : (ZMod q)ˣ, (right p b:ZMod (q^2))*(lift q b:ZMod (q^2))^j

theorem fiber (lo : 0<j) (hi : j<q-1) (a : U) :
    (∑ b : V, (t q (pair h.ne.symm (a,scale h.ne.symm*b)):R) * (lift q b:R)^j) =
      -(correction p q j) - p*block q j (index q a) := by
  simp only [carry h.ne.symm,Int.cast_sub,Int.cast_add,Int.cast_natCast,
    Int.cast_ite,Int.cast_zero,sub_mul,sum_sub_distrib]
  rw [← mul_sum,sum_zero lo hi,mul_zero,zero_sub,block,← interval
    (VariableOrbitGeneralIntervals.bound a)]
  simp only [ite_mul,zero_mul,mul_sum,mul_ite,mul_zero,correction]

theorem scale_power (j : ℕ) : (lift q (scale h.ne.symm):R)^j = (-(p:R))^(q*j) := by
  have e : ((scale h.ne.symm:Q).val:Q) = -p := ZMod.natCast_zmod_val _
  have eq : ((scale h.ne.symm:Q).val:Q) = ((-(p:R)).val:Q) := by
    have n := congrArg (VariableOrbitCMLift.red q) (ZMod.natCast_zmod_val (-(p:R)))
    rwa [map_natCast,map_neg,map_natCast,←e,eq_comm] at n
  rw [VariableOrbitCMTeich.formula,VariableOrbitCMTeich.power eq,ZMod.natCast_zmod_val,
    pow_mul]

theorem split (lo : 0<j) (hi : j<q-1) (a : U) :
    (∑ b : V, (t q (pair h.ne.symm (a,b)):R) * W p q j (pair h.ne.symm (a,b))) =
      (-(p:R))^(q*j) * (legendreSym p (a.val.val:ℤ):R) *
        (-(correction p q j) - p*block q j (index q a)) := by
  rw [← fiber h lo hi a, mul_sum]
  symm
  refine Fintype.sum_bijective _ (Group.mulLeft_bijective (scale h.ne.symm)) _ _ ?_
  intro b
  rw [crt h,map_mul,Units.val_mul,mul_pow,scale_power h,legendreSym,Int.cast_natCast,
    ZMod.natCast_zmod_val]
  ring

include h in
theorem compressed (three : p%4=3) (lo : 0<j) (hi : j<q-1) :
    value p q j (t q) = -(p:R)*(-(p:R))^(q*j) * short p q j := by
  rw [value,←Equiv.sum_comp (pair h.ne.symm).toEquiv,Fintype.sum_prod_type]
  change (∑ a : U, ∑ b : V, (t q (pair h.ne.symm (a,b)):R) *
    W p q j (pair h.ne.symm (a,b))) = _
  simp only [split h lo hi,mul_sub,sum_sub_distrib,←sum_mul,←mul_sum,vanish three,
    mul_zero,zero_mul,zero_sub]
  simp only [short,mul_sum,←sum_neg_distrib]
  apply sum_congr rfl
  intro a _
  ring

theorem formula (three : p%4=3) (ev : Even j) (lo : 0<j) (hi : j<q-1) :
    total h j = -4*((q:R)-1)*p*(-(p:R))^(q*j) * short p q j := by
  rw [VariableOrbitCMWeightFiber.projected h three ev,VariableOrbitCMWeightFiber.mixed h lo hi,
    compressed h three lo hi]
  ring


#print axioms compressed
#print axioms formula

end
end Proofs.Beal.VariableOrbitCMWeightInterval
