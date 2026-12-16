module

public import Proofs.Beal.VariableOrbitCMWeightInterval
import Mathlib.Tactic

/-! # Reducing lifted Legendre sums to the signed Bernoulli rows -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMWeightTwist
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

open VariableOrbitCMWeightInterval (block short formula)
open VariableOrbitCMWeightPure (pure to_range)
open VariableOrbitCMLift (red)
open VariableOrbitUniversalAlgebra (A B)
open VariableOrbitUniversalRows (partialSum)
open VariableOrbitProgressionConvolution (coeff_pack)
open VariableOrbitSafeParity (eps signed signed_sum)
open VariableOrbitSafeIntervals (symbol)
open VariableOrbitGeneralIntervals (sign)
open VariableOrbitProgressionTwist (moment)

variable (h : Range p q) {r j : ℕ}

theorem reduce_block (q j n : ℕ) [Fact q.Prime] :
    red q (block q j n) = partialSum q j n := by
  simp only [block,partialSum,map_sum,map_pow,map_natCast,pow_mul,ZMod.pow_card]

theorem reduce_short (safe : p=2*r+1) (j : ℕ) :
    red q (short p q j) = ∑ a : U, eps q r a * partialSum q j (index q a) := by
  simp only [short,map_sum,map_mul,map_intCast,reduce_block,symbol safe]

theorem sign_sum (safe : p=2*r+1) (three : p%4=3) : (∑ a : U, eps q r a) = 0 := by
  have e := congrArg (red q) (VariableOrbitCMWeightInterval.vanish (q:=q) three)
  simpa only [symbol safe,map_sum,map_intCast,map_zero] using e

theorem base (safe : p=2*r+1) (three : p%4=3) :
    red q (total h 0) = -2*signed r (A p q) := by
  have sum : (∑ n ∈ range p, (n:Q)*(legendreSym p (n:ℤ):Q)) =
      ∑ a : U, (a.val.val:Q)*eps q r a := by
    rw [← to_range (N:=p) (fun n => (n:Q)*(legendreSym p (n:ℤ):Q))]
    symm
    apply Fintype.sum_of_injective (fun a : U => (a:P)) Units.val_injective
    · intro a out
      have ha : a = 0 := by
        by_contra ne
        exact out ⟨Units.mk0 a ne,rfl⟩
      rw [ha,ZMod.val_zero,Nat.cast_zero,zero_mul]
    · intro a
      rw [symbol safe]
  rw [pure h three,signed_sum]
  simp only [map_mul,map_sub,map_one,map_ofNat,map_natCast,map_intCast,map_sum,
    ZMod.natCast_self,sum,A,coeff_pack,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,
    sign_sum safe three]
  ring

theorem mixed (safe : p=2*r+1) (three : p%4=3)
    (ev : Even j) (lo : 0<j) (hi : j<q-1) :
    red q (total h j) = 2*(p:Q)*signed r (B p q (q-1-j)) := by
  have eq : q-1-(q-1-j) = j := by omega
  rw [formula h three ev lo hi,signed_sum]
  simp only [map_mul,map_sub,map_one,map_neg,map_ofNat,map_natCast,map_pow,
    ZMod.natCast_self,reduce_short safe,B,coeff_pack,eq,index,pow_mul,ZMod.pow_card,
    mul_sum]
  apply sum_congr rfl
  intro a _
  ring

theorem base_iff (safe : p=2*r+1) (three : p%4=3) (odd : Odd q) :
    red q (total h 0) = 0 ↔ signed r (A p q) = 0 := by
  rw [base h safe three,mul_eq_zero]
  exact or_iff_right (neg_ne_zero.mpr (VariableOrbitProgressionConvolution.two_ne odd))

theorem mixed_iff (safe : p=2*r+1) (three : p%4=3) (odd : Odd q)
    (ev : Even j) (lo : 0<j) (hi : j<q-1) :
    red q (total h j) = 0 ↔ signed r (B p q (q-1-j)) = 0 := by
  rw [mixed h safe three ev lo hi,mul_eq_zero]
  exact or_iff_right (mul_ne_zero (VariableOrbitProgressionConvolution.two_ne odd)
    (VariableOrbitUniversalCut.prime_ne h.ne.symm))

theorem moment_eq (safe : p=2*r+1) (three : p%4=3) (odd : Odd q)
    (ev : Even j) (lo : 0<j) (hi : j<q-1) :
    red q (total h j) = -4*(p:Q)*(-(p:Q))^j * sign r h.ne.symm * moment p q j := by
  have ro : Odd r := by rw [Nat.odd_iff];omega
  rw [mixed h safe three ev lo hi,VariableOrbitGeneralTwist.mixed h.ne.symm safe ro odd,
    show q-1-(q-1-j)=j by omega]
  ring

theorem moment_iff (safe : p=2*r+1) (three : p%4=3) (odd : Odd q)
    (ev : Even j) (lo : 0<j) (hi : j<q-1) :
    red q (total h j) = 0 ↔ moment p q j = 0 := by
  rw [moment_eq h safe three odd ev lo hi,mul_eq_zero]
  have ne := VariableOrbitUniversalCut.prime_ne h.ne.symm
  have nz : (4:Q) ≠ 0 := by
    rw [show (4:Q)=2*2 by ring]
    exact mul_ne_zero (VariableOrbitProgressionConvolution.two_ne odd)
      (VariableOrbitProgressionConvolution.two_ne odd)
  exact or_iff_right (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr nz) ne)
    (pow_ne_zero _ (neg_ne_zero.mpr ne))) (VariableOrbitGeneralIntervals.nz h.ne.symm r))


#print axioms base
#print axioms mixed
#print axioms base_iff
#print axioms mixed_iff
#print axioms moment_eq
#print axioms moment_iff

end
end Proofs.Beal.VariableOrbitCMWeightTwist
