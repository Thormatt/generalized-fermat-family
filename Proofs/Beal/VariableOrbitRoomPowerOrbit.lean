module

public import Proofs.Beal.VariableOrbitRoomPowerPeriod
public import Proofs.Beal.VariableOrbitRoomScoreOrbit
public import Proofs.Beal.VariableOrbitRoomRationalField
import Mathlib.Tactic

/-! # Every nonrational character has a long Frobenius orbit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomPowerOrbit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitRoomPowerPeriod (Avoid)
open VariableOrbitRoomRationalField (Rational)
open VariableOrbitRoomScoreOrbit (conjugate power stable)
open VariableOrbitRoomSplitProduct (eig)
open VariableWitt

variable {q p k N : ℕ} [hq : Fact q.Prime] {K : Type*} [Field K] [CharP K q] [Finite K]
local notation "D" => DirichletCharacter (W q K) N

omit [Finite K] in
theorem iterate (χ : D) (j : ℕ) (x : ZMod N) :
    ρ q K ((conjugate^[j] χ) x) = (ρ q K (χ x))^(q^j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply',power,ih,pow_succ,pow_mul]

theorem vanish [NeZero N] (t : (ZMod N)ˣ → ℤ) (χ : D) (j r : ℕ) :
    (q:W q K)^r ∣ eig t (conjugate^[j] χ) ↔ (q:W q K)^r ∣ eig t χ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',stable,ih]

variable [hp : Fact p.Prime] (a : Preliminary p q) (h : Avoid k p q)
local notation "U" => (ZMod (p*q))ˣ
local notation "C" => DirichletCharacter (W q K) (p*q)

include a

omit [Finite K] [CharP K q] in
theorem exponent (χ : C) (u : U) :
    (ρ q K (χ (u:ZMod (p*q))))^((q-1)*orderOf (q:ZMod p)) = 1 := by
  rw [←map_pow,←map_pow,←Units.val_pow_eq_pow_val,VariableOrbitRoomPowerPeriod.exponent a,
    Units.val_one,map_one,map_one]

include h

omit [Finite K] in
theorem short (χ : C) {i j : ℕ} (lt : i<j) (hi : j≤k)
    (eq : conjugate^[i] χ = conjugate^[j] χ) : Rational χ := by
  intro u
  apply VariableOrbitRoomPowerPeriod.collision h (exponent a χ u) lt hi
  rw [←iterate,←iterate,eq]

omit [Finite K] in
theorem distinct (χ : C) (bad : ¬Rational χ) :
    Function.Injective (fun i : Fin (k+1) => conjugate^[i.val] χ) := by
  intro i j eq
  rcases lt_trichotomy i.val j.val with lt | same | gt
  · exact (bad (short a h χ lt (Nat.le_of_lt_succ j.isLt) eq)).elim
  · exact Fin.ext same
  · exact (bad (short a h χ gt (Nat.le_of_lt_succ i.isLt) eq.symm)).elim

#print axioms iterate
#print axioms vanish
#print axioms exponent
#print axioms short
#print axioms distinct

end
end Proofs.Beal.VariableOrbitRoomPowerOrbit
