module

public import Proofs.Beal.VariableOrbitBTCoprime
public import Proofs.Beal.VariableOrbitBTProgression
public import Proofs.Beal.VariableOrbitRankPreliminary
import Mathlib.Tactic

/-! # Retaining index two and the exact gcd among preliminary candidates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBTIndex
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open Finset

open Filter
open scoped Classical Topology
open VariableOrbitBTCoprime (Good)
open VariableOrbitBTProgression (M s)
open VariableOrbitPlaneBox (space primes)
open VariableOrbitPairSparse (Sound)
open VariableOrbitRankPreliminary (candidates)
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitReverseReduction (Shift)

def pool (L X : ℕ) : Finset (ℕ × ℕ) :=
  {x ∈ candidates (M L) 2 (s L) 1 X | Nat.gcd (x.1-1) (x.2-1) = 2}

variable {L X p q : ℕ}

theorem above (hx : p ∈ primes (M L) (s L) X) : L < p := by
  have eq := (VariableOrbitPlaneBox.mem.mp hx).2.2
  change p % M L = (M L - 1) % M L at eq
  have four := VariableOrbitBTProgression.four L
  rw [Nat.mod_eq_of_lt (by omega : M L - 1 < M L)] at eq
  have le := Nat.mod_le p (M L)
  have h : 4*L ≤ M L := Nat.mul_le_mul_left _ (Nat.self_le_factorial _)
  omega

theorem mem (hx : (p,q) ∈ pool L X) :
    (p,q) ∈ space (M L) 2 (s L) 1 X ∧ ∃ (_ : Fact p.Prime) (_ : Fact q.Prime),
      Preliminary p q ∧ Shift p q ∧ Nat.gcd (p-1) (q-1) = 2 := by
  obtain ⟨m,co⟩ := mem_filter.mp hx
  obtain ⟨all,pp,pq,pre,vis⟩ := VariableOrbitRankPreliminary.mem m
  exact ⟨all,pp,pq,pre,vis,co⟩

theorem discard (large : 32 ≤ L) (X : ℕ) :
    #{x ∈ space (M L) 2 (s L) 1 X | Good x.1 x.2} ≤
      (pool L X).card + #{x ∈ space (M L) 2 (s L) 1 X | ¬Sound (1/2) x.1 x.2} := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  rintro ⟨p,q⟩ hx
  obtain ⟨m,pp,od,ix,co⟩ := mem_filter.mp hx
  by_cases ok : Sound (1/2) p q
  · have big : 32 < p := large.trans_lt (above (mem_product.mp m).1)
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨m,⟨⟨pp,od⟩,ok⟩,⟨pp,ix.symm⟩⟩,big⟩,co⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨m,ok⟩)

theorem bound (large : 100000000 ≤ L) : ∀ᶠ X : ℕ in atTop,
    44*(space (M L) 2 (s L) 1 X).card ≤
      100*#{x ∈ space (M L) 2 (s L) 1 X | Good x.1 x.2} →
    2*(space (M L) 2 (s L) 1 X).card ≤ 5*(pool L X).card := by
  have thin := VariableOrbitPairSparse.bound (by norm_num : (0:ℝ)<1/2)
    (VariableOrbitBTProgression.cop L) (by decide : Nat.Coprime 1 2)
  unfold VariableOrbitPlaneEscape.Rare at thin
  filter_upwards [thin.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/25))] with X low
  intro rows
  let S := space (M L) 2 (s L) 1 X
  by_cases pos : 0 < S.card
  · change (#{x ∈ S | ¬Sound (1/2) x.1 x.2}:ℝ) / (S.card:ℝ) < 1/25 at low
    rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul] at low
    have few : #{x ∈ S | ¬Sound (1/2) x.1 x.2} * 25 < S.card := by exact_mod_cast low
    have drop := discard (L:=L) (by omega) X
    unfold S at few
    omega
  change 2*S.card ≤ _
  omega

#print axioms above
#print axioms mem
#print axioms discard
#print axioms bound

end
end Proofs.Beal.VariableOrbitBTIndex
