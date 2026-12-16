module

public import Proofs.Beal.VariableOrbitJacobiLinear
import Mathlib.Tactic

/-! # A signed integral inverse for the full Jacobi relation

A single verified table over the integers suffices for every prime
which does not divide its denominator.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiIntegral
open Finset
open VariableOrbitJacobiLinear (Certificate accumulate counts all)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

variable {p q D : ℕ} [hp : Fact p.Prime] {L : ℕ → ℤ}
local notation "U" => (ZMod p)ˣ
local notation "Q" => ZMod q

def Inverse (p : ℕ) [Fact p.Prime] (L : ℕ → ℤ) (D : ℕ) : Prop :=
  ∀ j : (ZMod p)ˣ,
    ∑ i : (ZMod p)ˣ, ((i:ZMod p).val:ℤ)*L ((j*i:(ZMod p)ˣ):ZMod p).val =
      (D:ℤ)*((if j= -1 then 1 else 0) - (if j=1 then 1 else 0))

def weights (q : ℕ) [Fact q.Prime] (L : ℕ → ℤ) (D j : ℕ) : ℕ :=
  (2/(D:ZMod q)*(L j:ZMod q)).val

theorem certificate [Fact q.Prime] (inv : Inverse p L D) (unit : ¬q∣D) :
    Certificate q (-1:U) (weights q L D) := by
  intro j
  have nd : (D:Q)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr unit
  have e := congrArg (Int.castRingHom Q) (inv j)
  simp only [map_sum,map_mul,map_sub,map_natCast,Int.coe_castRingHom,
    Int.cast_ite,Int.cast_one,Int.cast_zero] at e
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [neg_neg,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,weights,
    ZMod.natCast_zmod_val,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  simp_rw [mul_left_comm _ (2/(D:Q))]
  rw [←mul_sum,e,←mul_assoc,div_mul_cancel₀ _ nd]
  ring

def check (p : ℕ) (L : ℕ → ℤ) (D j : ℕ) : Bool :=
  (accumulate p (fun i => (L i).toNat) j (p-1) : ℤ) -
  (accumulate p (fun i => (-L i).toNat) j (p-1) : ℤ) ==
    (D:ℤ)*((if j=p-1 then 1 else 0) - (if j=1 then 1 else 0))

theorem signed (L : ℕ → ℤ) (j : U) :
    ∑ i : U, ((i:ZMod p).val:ℤ)*L ((j*i:U):ZMod p).val =
      (accumulate p (fun i => (L i).toNat) (j:ZMod p).val (p-1) : ℤ) -
      (accumulate p (fun i => (-L i).toNat) (j:ZMod p).val (p-1) : ℤ) := by
  rw [←counts _ j,←counts _ j, Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul,Nat.cast_mul,←mul_sub]
  congr 1
  omega

theorem sound (test : all (check p L D) (p-1)) : Inverse p L D := by
  intro j
  have inj (i : U) : j=i ↔ (j:ZMod p).val=(i:ZMod p).val :=
    (Function.Injective.eq_iff (f:=fun a : U => (a:ZMod p).val)
      (fun _ _ h => Units.ext (ZMod.val_injective p h))).symm
  have e := VariableOrbitJacobiCheck.one test (ZMod.val_pos.mpr (Units.ne_zero j))
    (Nat.le_sub_one_of_lt (j:ZMod p).val_lt)
  rw [check,beq_iff_eq] at e
  simp only [signed,inj,Units.val_neg,Units.val_one,ZMod.val_neg_of_ne_zero (1:ZMod p),
    ZMod.val_one]
  exact e

theorem verified [Fact q.Prime] (test : all (check p L D) (p-1)) (unit : ¬q∣D) :
    Certificate q (-1:U) (weights q L D) :=
  certificate (sound test) unit

#print axioms certificate
#print axioms signed
#print axioms sound
#print axioms verified
end
end Proofs.Beal.VariableOrbitJacobiIntegral
