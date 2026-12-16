module

public import Proofs.Beal.VariableOrbitCMWeightPure
import Mathlib.Tactic

/-! # Mixed weights as a single Legendre floor sum modulo q squared -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMWeightCompare
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open Finset
open VariableAwayFields (Range exponent residue_square)
open VariableOrbitCMKernel (kernel x delta)
open VariableOrbitCMFloor (t)
open VariableOrbitCMWeightSum (total)
open VariableOrbitCMLift (red)
open VariableOrbitCMTeich (lift)
open VariableOrbitCompositeProjection (pair spec)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod (p*q))ˣ
local notation "R" => ZMod (q^2)

open VariableOrbitCMWeightFiber (projected value weight unit_of_red)
open VariableOrbitCMWeightPure (to_range)

variable (h : Range p q) {j : ℕ}

theorem vanish (lo : 0<j) (n : ℕ) (bad : ¬ n.Coprime (p*q)) :
    (legendreSym p (n:ℤ):R) * (n:R)^(q*j) = 0 := by
  by_cases hp' : p ∣ n
  · have eq : ((n:ℤ):ZMod p) = 0 := by
      rw [Int.cast_natCast,ZMod.natCast_eq_zero_iff]
      exact hp'
    rw [legendreSym,eq,MulChar.map_zero,Int.cast_zero,zero_mul]
  have hq' : q ∣ n := by
    by_contra nq
    exact bad (Nat.Coprime.mul_right (hp.out.coprime_iff_not_dvd.mpr hp').symm
      (hq.out.coprime_iff_not_dvd.mpr nq).symm)
  have two : 2 ≤ q*j := le_trans hq.out.two_le (Nat.le_mul_of_pos_right q lo)
  have eq : (n:R)^(q*j) = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact (pow_dvd_pow_of_dvd hq' 2).trans (pow_dvd_pow n two)
  rw [eq,mul_zero]

theorem floor_sum (lo : 0<j) :
    value p q j (t q) = ∑ n ∈ range (p*q),
      ((n/q:ℕ):R)*(legendreSym p (n:ℤ):R)*(n:R)^(q*j) := by
  rw [← to_range (N:=p*q) (fun n => ((n/q:ℕ):R)*(legendreSym p (n:ℤ):R)*(n:R)^(q*j))]
  apply Fintype.sum_of_injective (fun u : U => (u:ZMod (p*q))) Units.val_injective
  · intro a out
    have bad : ¬ a.val.Coprime (p*q) := by
      intro co
      have ua := (ZMod.isUnit_iff_coprime ..).mpr co
      rw [ZMod.natCast_zmod_val] at ua
      exact out ⟨ua.unit,ua.unit_spec⟩
    rw [mul_assoc,vanish lo _ bad,mul_zero]
  · intro u
    rw [t,Int.cast_natCast,weight,mul_assoc]

theorem mixed (three : p%4=3) (ev : Even j) (lo : 0<j) (hi : j<q-1) :
    total h j = 4*((q:R)-1) * ∑ n ∈ range (p*q),
      ((n/q:ℕ):R)*(legendreSym p (n:ℤ):R)*(n:R)^(q*j) := by
  rw [projected h three ev,VariableOrbitCMWeightFiber.mixed h lo hi,floor_sum lo,mul_assoc]

theorem normal (oq : Odd q) : IsUnit (4*((q:R)-1)) := by
  have q2 : (2:ZMod q) ≠ 0 := by
    rw [← Nat.cast_two,ne_eq,ZMod.natCast_eq_zero_iff]
    have := hq.out.two_le
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by obtain ⟨c,hc⟩ := oq; omega)
  apply unit_of_red
  rw [map_mul,map_sub,map_natCast,map_one,ZMod.natCast_self,map_ofNat,
    show (4:ZMod q)=2*2 by ring]
  simpa only [zero_sub,ne_eq,neg_eq_zero,one_ne_zero,not_false_eq_true] using
    mul_ne_zero (mul_ne_zero q2 q2) (neg_ne_zero.mpr (one_ne_zero : (1:ZMod q) ≠ 0))

theorem zero_iff (three : p%4=3) (oq : Odd q) (ev : Even j) (lo : 0<j) (hi : j<q-1) :
    total h j = 0 ↔ (∑ n ∈ range (p*q),
      ((n/q:ℕ):R)*(legendreSym p (n:ℤ):R)*(n:R)^(q*j)) = 0 := by
  rw [mixed h three ev lo hi,(normal oq).mul_right_eq_zero]


#print axioms mixed
#print axioms zero_iff

end
end Proofs.Beal.VariableOrbitCMWeightCompare
