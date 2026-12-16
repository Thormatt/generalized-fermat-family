module

public import Proofs.Beal.VariableOrbitJacobiCheck
import Mathlib.Tactic

/-! # Linear certificates for the full Jacobi residue-weight relation

Each translated relation uses the natural weight [i] on f(b/i). Collecting
the occurrence of f(j) gives [i] L([ji]), with no inversion on the table.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiLinear
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ

def Certificate (q : ℕ) (s : U) (L : ℕ → ℕ) : Prop :=
  ∀ j : U, ((∑ i : U, (i:ZMod p).val * L ((j*i:U):ZMod p).val) + (if j=1 then 1 else 0) +
    (if j= -s then 1 else 0)) ≡
    ((if j=s then 1 else 0) + (if j= -1 then 1 else 0)) [MOD q]

section Arithmetic

def accumulate (p : ℕ) (L : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accumulate p L j n + (n+1) * L ((j*(n+1))%p)

def check (p q s : ℕ) (L : ℕ → ℕ) (j : ℕ) : Bool :=
  (accumulate p L j (p-1) + (if j=1 then 1 else 0)
    + (if j=p-s then 1 else 0))%q ==
    ((if j=s then 1 else 0) + (if j=p-1 then 1 else 0))%q

abbrev all := VariableOrbitJacobiCheck.all

theorem units_sum (f : ℕ → ℕ) :
    (∑ i : U, f (i:ZMod p).val) = ∑ k ∈ range (p-1), f (k+1) := by
  symm
  let a (i : ℕ) (hi : i ∈ range (p-1)) : U :=
    Units.mk0 ((i+1:ℕ):ZMod p) (by
      have : i < p-1 := mem_range.mp hi
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have val (i) (hi : i ∈ range (p-1)) : (a i hi:ZMod p).val=i+1 := by
    change ((↑(i+1:ℕ):ZMod p).val)=_
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by have := mem_range.mp hi;omega)]
  apply sum_bij a
  · exact fun i hi => mem_univ _
  · intro i hi j hj eq
    have e := congrArg (fun u : U => (u:ZMod p).val) eq
    simpa only [val,Nat.add_left_inj] using e
  · intro j _
    have pos := ZMod.val_pos.mpr (Units.ne_zero j)
    have lt := (j:ZMod p).val_lt
    have inr : (j:ZMod p).val-1 ∈ range (p-1) := mem_range.mpr (by omega)
    refine ⟨_,inr,Units.ext (ZMod.val_injective p ?_)⟩
    rw [val _ inr]
    omega
  · intro i hi
    rw [val i hi]

theorem counts (L : ℕ → ℕ) (j : U) :
    (∑ i : U, (i:ZMod p).val * L ((j*i:U):ZMod p).val) =
      accumulate p L (j:ZMod p).val (p-1) := by
  have e (n : ℕ) : accumulate p L (j:ZMod p).val n =
      ∑ k ∈ range n, (k+1) * L (((j:ZMod p).val*(k+1))%p) := by
    induction n with
    | zero => simp [accumulate]
    | succ n ih => rw [accumulate,ih,sum_range_succ]
  simp only [e,Units.val_mul,ZMod.val_mul]
  exact units_sum (p:=p) (fun k => k * L (((j:ZMod p).val*k)%p))

theorem sound (s : U) (L : ℕ → ℕ)
    (test : all (check p q (s:ZMod p).val L) (p-1)) :
    Certificate q s L := by
  intro j
  have inj (i : U) : j=i ↔ (j:ZMod p).val=(i:ZMod p).val :=
    (Function.Injective.eq_iff (f:=fun a : U => (a:ZMod p).val)
      (fun _ _ h => Units.ext (ZMod.val_injective p h))).symm
  have e := VariableOrbitJacobiCheck.one test (ZMod.val_pos.mpr (Units.ne_zero j))
    (Nat.le_sub_one_of_lt (j:ZMod p).val_lt)
  rw [check,beq_iff_eq] at e
  let _ : NeZero (s:ZMod p) := ⟨Units.ne_zero s⟩
  simp only [counts,inj,Units.val_neg,Units.val_one,ZMod.val_neg_of_ne_zero (s:ZMod p),
    ZMod.val_neg_of_ne_zero (1:ZMod p),ZMod.val_one]
  exact e

end Arithmetic

variable {G : Type*} [CommGroup G]

theorem translate (f : U → G) (L : U → ℕ) :
    (∏ b : U, (∏ i : U, f (b*i⁻¹)^(i:ZMod p).val) ^ L b) =
    ∏ j : U, f j ^ (∑ i : U, (i:ZMod p).val * L (j*i)) := by
  simp_rw [←prod_pow_eq_pow_sum,←prod_pow,pow_mul]
  conv_lhs => rw [prod_comm]
  conv_rhs => rw [prod_comm]
  apply prod_congr rfl
  intro i _
  exact Fintype.prod_equiv (Equiv.mulRight i⁻¹)
    (fun b => (f (b*i⁻¹)^(i:ZMod p).val)^L b) (fun j => (f j^(i:ZMod p).val)^L (j*i))
    (fun b => by simp)

theorem combine (f : U → G) (kill : ∀ j, f j^q=1)
    (relations : ∀ b : U, ∏ i : U, f (b*i⁻¹)^(i:ZMod p).val=1)
    (s : U) {L : ℕ → ℕ} (test : Certificate q s L) :
    f 1*f (-s)=f s*f (-1) := by
  classical
  have e := (translate f (fun b => L (b:ZMod p).val)).symm
  simp only [relations,one_pow,prod_const_one] at e
  have eq := congrArg (fun a : U → G => ∏ j, a j) (funext (fun j =>
    pow_eq_pow_of_modEq (test j) (kill j)))
  have pite (x : G) (P : Prop) [Decidable P] :
      x^(if P then (1:ℕ) else 0) = if P then x else 1 := by split <;> simp
  simp only [pow_add,prod_mul_distrib,e,one_mul,pite,prod_ite_eq',mem_univ,ite_true] at eq
  exact eq

#print axioms translate
#print axioms combine
#print axioms sound

end
end Proofs.Beal.VariableOrbitJacobiLinear
