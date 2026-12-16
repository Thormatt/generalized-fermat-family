module

public import Proofs.Beal.VariableOrbitRoomRationalLift
public import Proofs.Beal.VariableOrbitRoomSplitProduct
public import Proofs.Beal.VariableOrbitRoomTeichPower
public import Proofs.Beal.VariableOrbitRoomScoreWitt
import Proofs.Beal.VariableOrbitOddDepthLift
import Mathlib.Tactic

/-! # Integer formula for the eigenvalue congruence at each precision -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomRationalValue
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableWitt
variable {N q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] [Finite K]
local notation "D" => DirichletCharacter (W q K) N
local notation "U" => (ZMod N)ˣ

open VariableOrbitRoomRationalField (Realizes Rational)
open VariableOrbitRoomSplitProduct (eig)
open VariableOrbitRoomTeichPower (value)
open Finset
set_option synthInstance.maxHeartbeats 200000

variable [NeZero N]

/-- Integer whose reduction is the character value at precision m+1. -/
def integer (m : ℕ) (t : U → ℤ) (ψ : U →* (ZMod q)ˣ) : ℤ :=
  ∑ u : U, t u * ((ψ u:ZMod q).val:ℤ)^(q^m)

theorem cast (m : ℕ) (t : U → ℤ) (ψ : U →* (ZMod q)ˣ) :
    (integer m t ψ:ZMod (q^(m+1))) = value m t ψ := by
  simp only [integer,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    VariableOrbitRoomTeichPower.sum]

variable (good : ¬q ∣ N.totient) (t : (ZMod N)ˣ → ℤ)
    (χ : DirichletCharacter (W q K) N) (ψ : (ZMod N)ˣ →* (ZMod q)ˣ)
    (eq : Realizes χ ψ)
include good eq

theorem term (m : ℕ) (u : U) :
    (q:W q K)^(m+1) ∣ χ (u:ZMod N) - ((ψ u:ZMod q).val:W q K)^(q^m) := by
  have rat : Rational χ := by
    intro v
    rw [←eq v,←map_pow,ZMod.pow_card]
  have stable (n : ℕ) : χ (u:ZMod N)^(q^n) = χ (u:ZMod N) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_mul,ih,VariableOrbitRoomRationalLift.fixed good χ rat]
  have h : (q:W q K) ∣ χ (u:ZMod N) - ((ψ u:ZMod q).val:W q K) := by
    rw [← VariableWitt.kernel,map_sub,map_natCast,←eq u, ZMod.castHom_apply,ZMod.cast_eq_val,sub_self]
  simpa only [stable m] using VariableOrbitOddDepthLift.power q m h

theorem criterion (m : ℕ) :
    (q:W q K)^(m+1) ∣ eig t χ ↔ (q:ℤ)^(m+1) ∣ integer m t ψ := by
  rw [← VariableOrbitRoomScoreWitt.congruence (q:=q) K]
  apply dvd_iff_dvd_of_dvd_sub
  simp only [eig,integer,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,←sum_sub_distrib]
  refine dvd_sum fun u _ => ?_
  rw [←mul_sub]
  exact dvd_mul_of_dvd_right (term good χ ψ eq m u) _

theorem lifted (m : ℕ) :
    (q:W q K)^(m+1) ∣ eig t χ ↔ value m t ψ = 0 := by
  rw [criterion good t χ ψ eq,←cast, ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]

theorem level (r : ℕ) :
    (q:W q K)^r ∣ eig t χ ↔ (q:ℤ)^r ∣ integer (r-1) t ψ := by
  cases r with
  | zero => simp
  | succ m => exact criterion good t χ ψ eq m

#print axioms cast
#print axioms term
#print axioms criterion
#print axioms lifted
#print axioms level

end
end Proofs.Beal.VariableOrbitRoomRationalValue
