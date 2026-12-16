module

public import Proofs.Beal.VariableOrbitJacobiAxisDivide
import Mathlib.Tactic

/-! # Computing one fixed-conductor axis coordinate using natural powers -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisTable
open Finset
open VariableOrbitJacobiAxisNumerator (numerator term piece)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6800

def weight (p r i : ℕ) : ℕ := r^2*i + p*(r-i)^2

def evaluate (p r t y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => evaluate p r t y n + weight p r ((y*t^n)%p)

def value (p d r y : ℕ) : ℕ :=
  let t := r^(d-1)%p
  let u := evaluate p r t ((p-1)*y) d
  let v := evaluate p r t y d
  ((u:ℤ)-v).natAbs

variable {p d : ℕ} [hp : Fact p.Prime] {a : ZMod p}
local notation "P" => ZMod p

theorem sum_eq (r t y n : ℕ) :
    evaluate p r t y n = ∑ j ∈ range n, weight p r ((y:P)*(t:P)^j).val := by
  induction n with
  | zero => simp [evaluate]
  | succ n ih =>
    rw [evaluate,ih,sum_range_succ]
    congr 2
    rw [←Nat.cast_pow,←Nat.cast_mul,ZMod.val_natCast]

theorem inverse (ord : orderOf a=d) (long : 1<d) :
    ((a.val^(d-1)%p:ℕ):P) = a⁻¹ := by
  have per := IsPrimitiveRoot.iff_orderOf.mpr ord
  have pos : 0<d := by omega
  rw [ZMod.natCast_mod,Nat.cast_pow,ZMod.natCast_zmod_val]
  apply mul_right_cancel₀ (per.ne_zero pos.ne')
  rw [←pow_succ,Nat.sub_add_cancel pos,per.pow_eq_one,inv_mul_cancel₀ (per.ne_zero pos.ne')]

theorem read (ord : orderOf a=d) (long : 1<d) (y : ℕ) :
    value p d a.val y=(numerator d a (y:P)).natAbs := by
  have n : (((p-1)*y:ℕ):P) = -(y:P) := by
    rw [Nat.cast_mul,Nat.cast_sub hp.out.one_le,ZMod.natCast_self,Nat.cast_one]
    ring
  simp only [value,sum_eq,inverse ord long,n,
    Nat.cast_sum,←sum_sub_distrib,numerator]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv,inv_pow,neg_mul]
  simp only [weight,term,piece,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  ring

variable {q : ℕ} [hq : Fact q.Prime]
theorem factor (ne : p≠q) (ord : orderOf a=d) (long : 1<d) (y : ℕ)
    (hit : q ∣ (numerator d a (y:P)).natAbs) :
    q ∣ value p d a.val y / p := by
  have cop := (Nat.coprime_primes hp.out hq.out).mpr ne
  have dv := cop.mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp (VariableOrbitJacobiAxisDivide.scaled ord long (y:P))) hit
  rw [read ord long]
  rcases dv with ⟨k,h⟩
  rw [h,mul_assoc,Nat.mul_div_cancel_left _ hp.out.pos]
  exact dvd_mul_right ..

#print axioms read
#print axioms factor
end
end Proofs.Beal.VariableOrbitJacobiAxisTable
