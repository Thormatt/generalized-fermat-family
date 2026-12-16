module

public import Proofs.Beal.VariableOrbitTwinHistDigit
public import Proofs.Beal.VariableOrbitRoomFourier
import Mathlib.Tactic

/-! # A single exact cyclic product computes all logarithmic correlation coefficients -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinCorr
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRoomFourier (corr)
open VariableOrbitRoomEuler (weight)
open VariableOrbitCyclicProduct (cyclic value)
open VariableOrbitCyclicFold (radix reduce)
open VariableOrbitTwinHistDigit (read formula)
open Finset
variable {n b : ℕ} [NeZero n]
local notation "V" => ZMod n → ℕ

def flip (f : V) (i : ZMod n) := f (-i)

theorem convolution (f : V) : corr f=cyclic (weight f) (flip f) := by
  funext d
  rw [corr,cyclic,←Equiv.sum_comp (Equiv.addLeft d)
    (fun i : ZMod n => weight f i * flip f (d-i))]
  exact sum_congr rfl fun i _ => by simp [flip]

theorem cast (f : V) (B : ℕ) {R : Type*} [CommSemiring R] :
    ((value B f:ℕ):R) = value (B:R) f := by
  simp only [value,Nat.cast_id,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

theorem fold (f : V) (hb : 0 < b) (small : ∀ i, corr f i+1 < b) :
    value b (corr f) = value b (weight f) * value b (flip f) % (b^n-1) := by
  rw [formula]
  symm
  apply reduce _ small
  rw [Nat.cast_mul,cast,cast,convolution,VariableOrbitCyclicProduct.mul (radix hb n)]

def columns (f : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => columns f b k + f k * b^k

theorem column_sum (f : ℕ → ℕ) (b k : ℕ) :
    columns f b k = ∑ i ∈ range k, f i * b^i := by
  induction k with
  | zero => simp [columns]
  | succ k ih => rw [columns,ih,sum_range_succ]

theorem columns_value (f : ℕ → ℕ) (u : V) (b : ℕ) (eq : ∀ i : ZMod n, f i.val=u i) :
    columns f b n = value b u := by
  rw [column_sum,VariableOrbitCyclicFold.coeffs]
  refine sum_congr rfl fun i hi => ?_
  have z := eq i
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi)] at z
  rw [z,Nat.cast_id]

def digit (d H j : ℕ) := H / d^j % d

def code (n d b H : ℕ) :=
  columns (fun j => digit d H j * j) b n *
    columns (fun j => digit d H ((n-j)%n)) b n % (b^n-1)

theorem neg_val (i : ZMod n) : (-i).val=(n-i.val)%n := by
  have e : (((n-i.val:ℕ):ZMod n))= -i := by
    rw [Nat.cast_sub (le_of_lt i.val_lt),ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub]
  exact (congrArg ZMod.val e).symm.trans (ZMod.val_natCast _ _)

theorem compute (f : V) {d H a : ℕ} (packed : value d f=H)
    (bound : ∀ i, f i ≤ a) (ha : a < d) (hb : n*(a*n*a)+1 < b) :
    value b (corr f) = code n d b H ∧ ∀ i : ZMod n, digit b (code n d b H) i.val = corr f i := by
  have raw (i : ZMod n) : digit d H i.val=f i := by
    rw [digit,←packed]
    exact read (fun j => lt_of_le_of_lt (bound j) ha) _
  have small (i : ZMod n) : corr f i+1 < b := by
    rw [convolution]
    have w (j : ZMod n) : weight f j ≤ a*n := Nat.mul_le_mul (bound j) j.val_lt.le
    exact lt_of_le_of_lt (Nat.add_le_add_right
      (VariableOrbitCyclicProduct.bound w (fun j => bound (-j)) i) _) hb
  have r : value b (corr f) = code n d b H := by
    rw [fold f (by omega) small,code,columns_value _ (weight f) b
      (fun i => by rw [weight,raw]),columns_value _ (flip f) b (fun i => ?_)]
    rw [flip,←neg_val,raw]
  refine ⟨r,fun i => ?_⟩
  rw [digit,←r]
  exact read (fun j => Nat.lt_of_succ_lt (small j)) _

#print axioms convolution
#print axioms fold
#print axioms compute

end
end Proofs.Beal.VariableOrbitTwinCorr
