module

public import Proofs.Beal.VariableOrbitRayAuxLocal
public import Proofs.Beal.VariableOrbitRayAuxDirect
import Mathlib.Tactic

/-! # Virtual-unit detection from prescribed symbol tables -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxVirtual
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

open VariableOrbitRayAuxLocal
open VariableOrbitRayAuxDirect (Virtual Test)

/-- Pairwise differences eliminate the unknown additive constant. -/
def Separates (d : P → M) (lg : M → Q) (family : (P → Q) → Prop) : Prop :=
  ∀ f, family f → ¬ Constant f → ∀ x, ∃ i j : P, i ≠ 0 ∧ j ≠ 0 ∧
    Y d x i ≠ 0 ∧ Y d x j ≠ 0 ∧ lg (Y d x i) - lg (Y d x j) ≠ f i - f j

theorem sieve_iff : Sieve d lg family ↔ Separates d lg family := by
  constructor
  · intro h f hf nc x
    by_contra! none
    apply nc
    apply h f hf x
    by_cases visible : ∃ j : P, j ≠ 0 ∧ Y d x j ≠ 0
    · obtain ⟨j,hj,vj⟩ := visible
      refine ⟨lg (Y d x j) - f j,fun i hi vi => ?_⟩
      have diff := none i j hi hj vi vj
      rw [←add_sub_assoc,eq_sub_iff_add_eq]
      exact (sub_eq_sub_iff_add_eq_add.mp diff)
    exact ⟨0,fun i hi vi => (visible ⟨i,hi,vi⟩).elim⟩
  intro h f hf x matched
  obtain ⟨c,eq⟩ := matched
  by_contra nc
  obtain ⟨i,j,hi,hj,vi,vj,neq⟩ := h f hf nc x
  exact neq (by rw [eq i hi vi,eq j hj vj,add_sub_add_right_eq_sub])

variable {ι : Type*}

/-- Tables constant on each color. For example the fibers of i ↦ i^((p-1)/3)
give the cubic partition when p is congruent to one modulo three. -/
def Colors (label : P → ι) (f : P → Q) : Prop :=
  ∀ i : P, i ≠ 0 → ∀ j : P, j ≠ 0 → label i = label j → f i = f j

/-- Every projective slope either has a conflicting pair of visible labels
of the same color or has a visible representative of each color with
a common logarithm. -/
def Partition (d : P → M) (lg : M → Q) (label : P → ι) : Prop :=
  ∀ x, (∀ i : P, i ≠ 0 → ∀ j : P, j ≠ 0 → label i = label j →
    Y d x i ≠ 0 → Y d x j ≠ 0 → lg (Y d x i) = lg (Y d x j)) →
    ∃ c : Q, ∀ i : P, i ≠ 0 → ∃ j : P, j ≠ 0 ∧ label i = label j ∧
      Y d x j ≠ 0 ∧ lg (Y d x j) = c

theorem partition {label : P → ι} (clear : Partition d lg label) :
    Sieve d lg (Colors label) := by
  intro f hf x matched
  obtain ⟨c,eq⟩ := matched
  obtain ⟨t,rows⟩ := clear x fun i hi j hj same vi vj => by
    rw [eq i hi vi,eq j hj vj,hf i hi j hj same]
  refine ⟨t-c,fun i hi => ?_⟩
  obtain ⟨j,hj,same,vj,val⟩ := rows i hi
  rw [hf i hi j hj same,eq_sub_iff_add_eq,←eq j hj vj,val]

omit hq in
/-- In particular one can reject each slope except the two constant
normal forms just by exhibiting one pair with identical labels. -/
theorem survivors {label : P → ι} (nd : ∀ i, i ≠ 0 → d i ≠ 0)
    (kill : ∀ x, x ≠ (false,some 0) → x ≠ (true,none) →
      ∃ i j : P, i ≠ 0 ∧ j ≠ 0 ∧ label i = label j ∧
        Y d x i ≠ 0 ∧ Y d x j ≠ 0 ∧ lg (Y d x i) ≠ lg (Y d x j)) :
    Partition d lg label := by
  intro x agree
  by_cases ha : x = (false,some 0)
  · subst x
    exact ⟨lg 1,fun i hi => ⟨i,hi,rfl,by simp [Y,point]⟩⟩
  by_cases hb : x = (true,none)
  · subst x
    exact ⟨lg 1,fun i hi => ⟨i,hi,rfl,by simp [Y,point,nd i hi]⟩⟩
  obtain ⟨i,j,hi,hj,same,vi,vj,ne⟩ := kill x ha hb
  exact (ne (agree i hi j hj same vi vj)).elim

variable {K : Type*} [Field K] [NumberField K]
    {z : K} (hz : IsPrimitiveRoot z p)


/-- The arithmetic input at the virtual units. No factorization of u or
principality of its ideal root is required. -/
def Detect (d : P → M) (lg : M → Q) (family : (P → Q) → Prop) : Prop :=
  ∀ u : O K, u ≠ 0 → Virtual q u → ∀ r : ℤ, ¬ (q:ℤ) ∣ r →
    (q:O K)^2 ∣ u-(r:O K) → ∃ f, family f ∧ Realizes hz d lg u f ∧
      (Constant f → ∃ y : O K, u = y^q)

include hz

theorem test (log : Log lg) (np : (p:M) ≠ 0) (nd : ∀ i, i ≠ 0 → d i ≠ 0)
    (sieve : Sieve d lg family) (detect : Detect hz d lg family) : Test hz q := by
  intro u hv r hr hd a b hab H hH n eq
  by_cases zero : u = 0
  · exact ⟨0,zero.trans (zero_pow hq.out.ne_zero).symm⟩
  obtain ⟨f,hf,table,recover⟩ := detect u zero hv r hr hd
  exact recover (collapse hz log np nd sieve hf table hab hH n eq)

theorem labeled {label : P → ι}
    (log : Log lg) (np : (p:M) ≠ 0) (nd : ∀ i, i ≠ 0 → d i ≠ 0)
    (clear : Partition d lg label) (detect : Detect hz d lg (Colors label)) : Test hz q :=
  test hz log np nd (partition clear) detect

#print axioms sieve_iff
#print axioms partition
#print axioms survivors
#print axioms test
#print axioms labeled

end
end Proofs.Beal.VariableOrbitRayAuxVirtual
