module

public import Proofs.Beal.VariableOrbitRayAuxSymbol
import Mathlib.Tactic

/-! # Normalize a slope without losing the place at infinity -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxNormalize
open Finset NumberField VariableUnits VariableRealFactor
open VariableOrbitRayUnitEquation (index Common)
noncomputable section
set_option maxHeartbeats 800000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p

open VariableOrbitRayAuxResidue
open VariableOrbitRayAuxSymbol (Log)
open VariableOrbitRayAuxConstant (Compatible)
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
local notation "M" => ZMod ℓ

variable {d : ZMod p → ZMod ℓ} {lg : ZMod ℓ → ZMod q}

theorem infinite {a b : ℤ} (hab : IsCoprime a b) (zero : (a:M)+b = 0) :
    (a:M)*b ≠ 0 := by
  obtain ⟨u,v,huv⟩ := hab
  have one := congrArg (Int.castRingHom M) huv
  simp only [map_mul,map_add,map_one,Int.coe_castRingHom] at one
  intro prod
  rcases mul_eq_zero.mp prod with ha|hb
  · rw [ha,zero_add] at zero
    simp [zero,ha] at one
  rw [hb,add_zero] at zero
  simp [zero,hb] at one

omit hp in
theorem normalize (d : P → M) {a b : ℤ} (hab : IsCoprime a b) :
    ∃ (x : Option M) (s : M), s ≠ 0 ∧
      ∀ i : P, ((a:M)+b)^2 - d i * ((a:M)*b) = s * point d x i := by
  by_cases h : (a:M)+b = 0
  · refine ⟨none,-((a:M)*b),neg_ne_zero.mpr (infinite hab h),fun i => ?_⟩
    rw [point,h]
    ring
  refine ⟨some (((a:M)*b)/((a:M)+b)^2),((a:M)+b)^2,
    pow_ne_zero _ h,fun i => ?_⟩
  rw [point]
  field_simp

theorem compatible (log : Log lg) (np : (p:M) ≠ 0) (nd : ∀ a, a ≠ 0 → d a ≠ 0)
    (e : Word p q) {a b : ℤ} (hab : IsCoprime a b)
    {n : ℕ} {k : Bool} (eq : ∀ i : P, i ≠ 0 → ∃ u : M,
      (p:M)^n * (((a:M)+b)^2 - d i*((a:M)*b)) =
        (if k then d i else 1) * (factor d e i * u^q)) :
    Compatible (lg ∘ d) e (fun x i => Y d x i ≠ 0) (fun x i => lg (Y d x i)) := by
  obtain ⟨x,s,hs,h⟩ := normalize d hab
  refine ⟨(k,x),-lg ((p:M)^n*s),fun i hi hy => ?_⟩
  obtain ⟨u,hu⟩ := eq i hi
  apply VariableOrbitRayAuxSymbol.read log nd e hi (u := u)
    (mul_ne_zero (pow_ne_zero _ np) hs) hy
  have nz : (if k then d i else 1) ≠ 0 := by split <;> simp [nd i hi]
  rw [h i,←mul_assoc] at hu
  change (p:M)^n*s*(point d x i / (if k then d i else 1)) = _
  rw [←mul_div_assoc,hu,mul_div_cancel_left₀ _ nz]

#print axioms normalize
#print axioms compatible

end
end Proofs.Beal.VariableOrbitRayAuxNormalize
