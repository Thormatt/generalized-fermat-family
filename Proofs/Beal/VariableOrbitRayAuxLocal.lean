module

public import Proofs.Beal.VariableOrbitRayAuxNormalize
import Mathlib.Tactic

/-! # Projective logarithms of integral elements at split auxiliary places -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxLocal
open Finset NumberField VariableUnits VariableRealFactor
noncomputable section
set_option maxHeartbeats 800000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p
open VariableOrbitRayAuxResidue (point Y)
open VariableOrbitRayAuxSymbol (Log)
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
local notation "M" => ZMod ℓ
variable {d : ZMod p → ZMod ℓ} {lg : ZMod ℓ → ZMod q}
    {family : (ZMod p → ZMod q) → Prop}

/-- Constancy concerns only the nonzero indices of the auxiliary table. -/
def Constant (f : P → Q) : Prop := ∃ c : Q, ∀ i, i ≠ 0 → f i = c

/-- Permit an arbitrary additive offset and omit exactly the zero residues. -/
def Match (d : P → M) (lg : M → Q) (f : P → Q) (x : Bool × Option M) : Prop :=
  ∃ c : Q, ∀ i, i ≠ 0 → Y d x i ≠ 0 → lg (Y d x i) = f i + c

/-- A finite projective obstruction for a chosen family of symbol tables. -/
def Sieve (d : P → M) (lg : M → Q) (family : (P → Q) → Prop) : Prop :=
  ∀ f, family f → ∀ x, Match d lg f x → Constant f

variable {K : Type*} [Field K] [NumberField K]
    {z : K} (hz : IsPrimitiveRoot z p)

/-- The same character table up to a single global offset. The value of the
logarithm at zero plays no role. -/
def Realizes (d : P → M) (lg : M → Q) (u : O K) (f : P → Q) : Prop :=
  ∃ c : Q, ∀ i, i ≠ 0 → ∃ φ : O K →+* M, φ (delta hz) = d i ∧
    (φ u ≠ 0 → lg (φ u) = f i + c)

include hz

theorem localize (log : Log lg) (np : (p:M) ≠ 0) (nd : ∀ i, i ≠ 0 → d i ≠ 0)
    {u : O K} {f : P → Q} (table : Realizes hz d lg u f)
    {a b : ℤ} (hab : IsCoprime a b) {H : O K} (hH : H = 1 ∨ H = delta hz)
    (n : ℕ) (eq : (p:O K)^n * quadratic hz a b = H * u) :
    ∃ x, Match d lg f x := by
  obtain ⟨k,hk⟩ : ∃ k : Bool, H = if k then delta hz else 1 := by
    rcases hH with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨x,s,hs,proj⟩ := VariableOrbitRayAuxNormalize.normalize d hab
  obtain ⟨c,red⟩ := table
  refine ⟨(k,x),c-lg ((p:M)^n*s),fun i hi hy => ?_⟩
  obtain ⟨φ,hφ,hlog⟩ := red i hi
  have hn : (if k then d i else 1) ≠ 0 := by split <;> simp [nd i hi]
  have he := congrArg φ eq
  rw [quadratic,hk] at he
  simp only [map_mul,map_pow,map_natCast,map_sub,map_add,map_intCast,apply_ite φ,
    map_one,hφ] at he
  rw [proj i,←mul_assoc] at he
  have heq : (p:M)^n*s*Y d (k,x) i = φ u := by
    change (p:M)^n*s*(point d x i / (if k then d i else 1)) = _
    rw [←mul_div_assoc,he,mul_div_cancel_left₀ _ hn]
  have nz := mul_ne_zero (pow_ne_zero n np) hs
  have he' := hlog (heq ▸ mul_ne_zero nz hy)
  rw [← heq,log _ _ nz hy] at he'
  rw [←add_sub_assoc,eq_sub_iff_add_eq,add_comm,he']

theorem collapse (log : Log lg) (np : (p:M) ≠ 0) (nd : ∀ i, i ≠ 0 → d i ≠ 0)
    (sieve : Sieve d lg family)
    {u : O K} {f : P → Q} (hf : family f) (table : Realizes hz d lg u f)
    {a b : ℤ} (hab : IsCoprime a b) {H : O K} (hH : H = 1 ∨ H = delta hz)
    (n : ℕ) (eq : (p:O K)^n * quadratic hz a b = H * u) : Constant f := by
  obtain ⟨x,hx⟩ := localize hz log np nd table hab hH n eq
  exact sieve f hf x hx

#print axioms localize
#print axioms collapse

end
end Proofs.Beal.VariableOrbitRayAuxLocal
