module

public import Proofs.Beal.VariableOrbitRayAuxResidue
import Mathlib.Tactic

/-! # The auxiliary logarithm of a circular word -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxSymbol
open Finset NumberField VariableUnits VariableRealFactor
open VariableOrbitRayUnitEquation (index Common)
noncomputable section
set_option maxHeartbeats 800000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p

open VariableOrbitRayAuxResidue
open VariableOrbitRayAuxPolynomial
open VariableOrbitRayUnitDual (nonzero)
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
local notation "M" => ZMod ℓ

/-- A residue character in additive coordinates. The value at zero is unused. -/
def Log (lg : M → Q) : Prop :=
  ∀ u v, u ≠ 0 → v ≠ 0 → lg (u*v) = lg u + lg v

variable {lg : ZMod ℓ → ZMod q}

theorem of_symbol {root : M} (hroot : IsPrimitiveRoot root q)
    (spec : ∀ x : M, x ≠ 0 → root ^ (lg x).val = x ^ ((ℓ-1)/q)) : Log lg := by
  intro u v hu hv
  apply ZMod.val_injective q
  apply hroot.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [spec _ (mul_ne_zero hu hv),mul_pow,←spec u hu,←spec v hv]
  exact (VariableOrbitRayFourier.add hroot.pow_eq_one (lg u) (lg v)).symm

variable (log : Log lg)
include log

theorem one : lg 1 = 0 := by
  have h := log 1 1 one_ne_zero one_ne_zero
  rw [one_mul,eq_comm,add_eq_left] at h
  exact h

theorem power {x : M} (hx : x ≠ 0) (n : ℕ) : lg (x^n) = n * lg x := by
  induction n with
  | zero => rw [pow_zero,one log,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ, log _ _ (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

theorem quotient {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) :
    lg (x/y) = lg x - lg y := by
  rw [eq_sub_iff_add_eq,←log _ _ (div_ne_zero hx hy) hy,div_mul_cancel₀ _ hy]

theorem product {ι : Type*} (s : Finset ι) (f : ι → M) (ne : ∀ i, f i ≠ 0) :
    lg (∏ i ∈ s, f i) = ∑ i ∈ s, lg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,one log]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,log _ _ (ne i) (prod_ne_zero_iff.mpr fun j _ => ne j),ih]

theorem word {d : ZMod p → ZMod ℓ} (nd : ∀ a, a ≠ 0 → d a ≠ 0)
    (e : Word p q) {a : P} (ha : a ≠ 0) :
    lg (factor d e a) = W (lg ∘ d) e a := by
  have nz (i : J p) := nd _ (mul_ne_zero ha (nonzero i))
  have div (i : J p) := div_ne_zero (nz i) (nd a ha)
  rw [factor,product log _ _ (fun i => pow_ne_zero _ (div i))]
  refine sum_congr rfl fun i _ => ?_
  rw [power log (div i),ZMod.natCast_zmod_val,quotient log (nz i) (nd a ha)]
  rfl

theorem read {d : ZMod p → ZMod ℓ} (nd : ∀ a, a ≠ 0 → d a ≠ 0)
    (e : Word p q) {a : P} (ha : a ≠ 0) {u v y : M} (hv : v ≠ 0) (hy : y ≠ 0)
    (eq : v*y = factor d e a*u^q) :
    lg y = W (lg ∘ d) e a + -lg v := by
  have nz := eq ▸ (mul_ne_zero hv hy : v*y ≠ 0)
  have nu : u ≠ 0 := fun zero => nz (by rw [zero,zero_pow hq.out.ne_zero,mul_zero])
  have h := congrArg lg eq
  rw [log _ _ hv hy,log _ _ (factor_ne nd e ha) (pow_ne_zero _ nu),word log nd e ha,
    power log nu,ZMod.natCast_self,zero_mul,add_zero,add_comm] at h
  rw [←sub_eq_add_neg,eq_sub_iff_add_eq,h]

#print axioms of_symbol
#print axioms word
#print axioms read

end
end Proofs.Beal.VariableOrbitRayAuxSymbol
