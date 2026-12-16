module

public import Proofs.Beal.VariableOrbitRayUnitDigit
public import Proofs.Beal.VariableOrbitRayFourier
import Proofs.Beal.VariableOrbitRayAxis
import Mathlib.Tactic

/-! # A scalar congruence gives a constant split-digit vector -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayUnitEquation
open Finset NumberField VariableWitt VariableUnits VariableOrbitRayUnitDigit
open VariableOrbitRayShiftDigit VariableOrbitRayShiftDouble
open VariableOrbitRayFourier (phase primitive)
noncomputable section
set_option maxHeartbeats 1150000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p
local notation "R" => W q (ZMod q)
local notation "π" => ρ q (ZMod q)

def index (i : J p) : P := ((i.val+2:ℕ):P)
def row (w : Q) (a : P) := d q (phase w a)

def Common (v : P → Q) (e : Word p q) : Prop :=
  ∃ c : Q, ∀ a : P, a ≠ 0 →
    ∑ i : J p, e i * (v (a * index i) - v a) = c

theorem phase_index {w : Q} (hw : IsPrimitiveRoot w p) (a : P) (i : J p) :
    phase w (a * index i) = phase w a ^ (i.val+2) := by
  have lt : i.val+2 < p := by have := i.isLt; omega
  rw [VariableOrbitRayFourier.mul hw.pow_eq_one, index, phase,
    ZMod.val_natCast_of_lt lt]

theorem log_prod {I : Type*} (s : Finset I) (f : I → R) (nf : ∀ i, π (f i) ≠ 0) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact plain (by rw [map_one,one_pow])
  | @insert i s hi ih =>
    have ne : π (∏ j ∈ s, f j) ≠ 0 := by
      rw [map_prod]
      exact prod_ne_zero_iff.mpr (fun j _ => nf j)
    rw [prod_insert hi,sum_insert hi,product (nf i) ne,ih]

theorem scalar {x y : R} {r : ℤ} (hr : ¬ (q : ℤ) ∣ r)
    (hd : (q:R)^2 ∣ x*y^q - (r:R)) : D x = D (r:R) := by
  have lo := map_dvd π hd
  rw [map_pow,map_natCast,ZMod.natCast_self,zero_pow (by decide : 2≠0),zero_dvd_iff,
    map_sub,map_mul,map_pow,map_intCast,ZMod.pow_card,sub_eq_zero] at lo
  have nz : π x * π y ≠ 0 := lo.symm ▸ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr)
  have hi := map_dvd (WittVector.toZModPow q 2) hd
  rw [map_pow,map_natCast,←Nat.cast_pow,ZMod.natCast_self,zero_dvd_iff,
    map_sub,sub_eq_zero] at hi
  have same : D (x*y^q) = D (r:R) := by
    simp only [VariableOrbitRayShiftLocal.derivative (VariableOrbitRaySlopeMod.binary_spec q),hi]
  have ny := right_ne_zero_of_mul nz
  rw [product (left_ne_zero_of_mul nz) (by rw [map_pow]; exact pow_ne_zero _ ny),
      power ny,ZMod.natCast_self,zero_mul,add_zero] at same
  exact same

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)

theorem common {w : Q} (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (e : Word p q) (y : 𝓞 K) (r : ℤ) (hr : ¬ (q : ℤ) ∣ r)
    (hd : (q : 𝓞 K)^2 ∣ (∏ i : J p, unit hz i ^ (e i).val) * y^q - (r : 𝓞 K)) :
    Common (row w) e := by
  refine ⟨D (r:R)/2,fun a na => ?_⟩
  obtain ⟨φ,hφ⟩ := evaluate hz (primitive hw na)
  have h := map_dvd φ hd
  rw [map_pow,map_natCast,map_sub,map_mul,map_prod,map_pow,map_intCast] at h
  have nz (i : J p) : π (φ (unit hz i)) ≠ 0 := (((isUnit hz i).map φ).map π).ne_zero
  have logs := scalar hr h
  rw [log_prod _ _ (fun j => by rw [map_pow,map_pow]; exact pow_ne_zero _ (nz j))] at logs
  rw [eq_div_iff (VariableOrbitRayAxis.two odd),sum_mul,←logs]
  refine sum_congr rfl fun i _ => ?_
  rw [map_pow,power (nz i),ZMod.natCast_zmod_val,unit_digit hz odd (primitive hw na) φ hφ,
    row,row,phase_index hw]
  ring

#print axioms scalar
#print axioms common

end
end Proofs.Beal.VariableOrbitRayUnitEquation
