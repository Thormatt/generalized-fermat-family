module

public import Proofs.Beal.VariableOrbitRayAuxConstant
import Mathlib.Tactic

/-! # Reduction of the real quadratic equation at auxiliary places -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxResidue
open Finset NumberField VariableUnits VariableRealFactor
open VariableOrbitRayUnitEquation (index Common)
noncomputable section
set_option maxHeartbeats 800000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p

open VariableOrbitRayUnitDual (nonzero)
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
local notation "M" => ZMod ℓ

def point (d : P → M) (x : Option M) (a : P) : M :=
  match x with
  | none => d a
  | some t => 1-d a*t

def Y (d : P → M) (x : Bool × Option M) (a : P) : M :=
  point d x.2 a / (if x.1 then d a else 1)

def factor (d : P → M) (e : Word p q) (a : P) : M :=
  ∏ i : J p, (d (a*index i) / d a) ^ (e i).val

omit hq in
theorem factor_ne {d : ZMod p → ZMod ℓ} (nd : ∀ a, a ≠ 0 → d a ≠ 0)
    (e : Word p q) {a : P} (ha : a ≠ 0) : factor d e a ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _
    (div_ne_zero (nd _ (mul_ne_zero ha (nonzero i))) (nd a ha))

variable {K : Type*} [Field K] [NumberField K]
    {z : K} (hz : IsPrimitiveRoot z p)

variable {d : ZMod p → ZMod ℓ}
include hz

omit hq in
theorem reduce (e : Word p q) (φ : O K →+* M) (a : P) (nd : d a ≠ 0)
    (hh : ∀ i : J p, d a * φ (circular hz i : O K) = d (a*index i)) :
    φ (unitWord hz e : O K) = factor d e a := by
  simp only [unitWord,Units.coe_prod,Units.val_pow_eq_pow_val,map_prod,map_pow,factor]
  refine prod_congr rfl fun i _ => ?_
  rw [←hh i,mul_div_cancel_left₀ _ nd]

omit hq in
theorem equation (nd : ∀ a, a ≠ 0 → d a ≠ 0)
    (hφ : ∀ a : P, a ≠ 0 → ∃ φ : O K →+* M, φ (delta hz) = d a ∧
      ∀ i : J p, d a * φ (circular hz i : O K) = d (a*index i))
    (e : Word p q) (y : O K) {a b : ℤ} {H : O K} (hH : H = 1 ∨ H = delta hz)
    (n : ℕ) (eq : (p:O K)^n * quadratic hz a b = H * ((unitWord hz e:O K)*y^q)) :
    ∃ k : Bool, ∀ i : P, i ≠ 0 → ∃ u : M,
      (p:M)^n * (((a:M)+b)^2 - d i*((a:M)*b)) =
        (if k then d i else 1) * (factor d e i * u^q) := by
  obtain ⟨k,hk⟩ : ∃ k : Bool, H = if k then delta hz else 1 := by
    rcases hH with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  refine ⟨k,fun i hi => ?_⟩
  obtain ⟨φ,hz',hh⟩ := hφ i hi
  refine ⟨φ y,?_⟩
  have he := congrArg φ eq
  rw [quadratic,hk] at he
  simp only [map_mul,map_pow,map_natCast,map_sub,map_add,map_intCast,apply_ite φ,
    map_one,hz',reduce hz e φ i (nd i hi) hh] at he
  exact he

#print axioms reduce
#print axioms equation

end
end Proofs.Beal.VariableOrbitRayAuxResidue
