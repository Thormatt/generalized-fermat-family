module

public import Proofs.Beal.VariableOrbitCyclicFold
import Mathlib.Tactic

/-! # A single packed cyclic product with a prescribed antisymmetric output

The target δ₀−δₕ is tested by adding one copy of the digit bʰ.
The radix n q²+3 bounds the product even after this addition.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepConvolution
open Finset
open VariableOrbitCyclicProduct (cyclic value)
open VariableOrbitCyclicPack (pack)
open VariableOrbitCyclicFold (vec)
set_option maxHeartbeats 1200000

def radix (n q : ℕ) := n*(q*q)+3

def encode (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => encode b f n + b^n*f n

def digit (q word i : ℕ) := word/q^i%q

def expand (b q : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,w => w%q + b * expand b q n (w/q)

def test (n q h : ℕ) (f : ℕ → ℕ) (w : ℕ) : Bool :=
  let b := radix n q
  let u := encode b f n * expand b q n w + b^h
  VariableOrbitCyclicPack.check q b n (u%(b^n-1)) 1

theorem encode_eq (b n : ℕ) (f : ℕ → ℕ) : encode b f n = pack b n f := by
  rw [VariableOrbitCyclicPack.formula]
  induction n with
  | zero => simp [encode]
  | succ n ih => rw [encode,ih,sum_range_succ,mul_comm (b^n)]

theorem expand_eq (b q n w : ℕ) : expand b q n w = pack b n (digit q w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [expand,pack,ih]
    unfold digit
    simp only [pow_zero,Nat.div_one,Nat.div_div_eq_div_mul,pow_succ']

noncomputable section
variable {n q h w : ℕ} [NeZero n] {f : ℕ → ℕ}

def mark (n h : ℕ) (x : ZMod n) : ℕ := if x=(h:ZMod n) then 1 else 0

theorem shift {R : Type*} [CommSemiring R] (b : R) (lt : h<n) :
    value b (mark n h) = b^h := by
  simp only [value,mark,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,↓reduceIte,ZMod.val_natCast_of_lt lt]

theorem sound (pos : 0<q) (lt : h<n) (bound : ∀ i, f i ≤ q) (ok : test n q h f w)
    (j : ZMod n) :
    ((∑ i : ZMod n, f i.val * digit q w (j-i).val) + (if j=(h:ZMod n) then 1 else 0))
      ≡ (if j=0 then 1 else 0) [MOD q] := by
  let b := radix n q
  let F := vec n f
  let G := vec n (digit q w)
  let H := cyclic F G + mark n h
  have lim (i : ZMod n) : H i + 1 < b := by
    have a := VariableOrbitCyclicProduct.bound (u:=F) (v:=G) (a:=q) (b:=q)
      (fun x => bound x.val) (fun _ => (Nat.mod_lt _ pos).le) i
    have d : mark n h i ≤ 1 := by unfold mark; split <;> decide
    change cyclic F G i + mark n h i + 1 < n*(q*q)+3
    omega
  have eq : ((encode b f n * expand b q n w + b^h:ℕ):ZMod (b^n-1)) =
      value (b:ZMod (b^n-1)) H := by
    rw [encode_eq,expand_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      VariableOrbitCyclicFold.cast,VariableOrbitCyclicFold.cast,VariableOrbitCyclicProduct.add,
      shift _ lt,VariableOrbitCyclicProduct.mul (VariableOrbitCyclicFold.radix
        (show 0<b by unfold b radix;omega) n)]
  have chk : VariableOrbitCyclicPack.check q b n
      ((encode b f n * expand b q n w + b^h)%(b^n-1)) 1 := ok
  rw [VariableOrbitCyclicFold.reduce H lim eq] at chk
  have a := VariableOrbitCyclicPack.checked (u:=fun i => H i)
    (fun i _ => Nat.lt_of_succ_lt (lim _)) chk j.val j.val_lt
  simp only [ZMod.natCast_zmod_val,ZMod.val_eq_zero] at a
  change H j % q = (if j=0 then 1 else 0) % q
  rw [←a,Nat.mod_mod]

#print axioms encode_eq
#print axioms expand_eq
#print axioms sound

end
end Proofs.Beal.VariableOrbitSweepConvolution
