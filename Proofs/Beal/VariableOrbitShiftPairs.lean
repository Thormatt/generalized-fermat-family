module

public import Proofs.Beal.VariableOrbitBridgePrimes
public import Proofs.Beal.VariableOrbitBridgeGrowing
import Mathlib.Tactic

/-! # Prime pairs selected by full odd order and a growing initial segment -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftPairs
noncomputable section

open Finset
open scoped Classical
open VariableOrbitBridgePrimes (box allBox)
open VariableOrbitReverseRange (Initial)

def k (t : ℕ) : ℕ := t^18 / 8

def Good (k p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  Odd (orderOf (q : ZMod p)) ∧ 2 * orderOf (q : ZMod p) = p - 1 ∧
    Initial p q (2*k+1)

def pairs (t : ℕ) : Finset (ℕ × ℕ) :=
  (box (t^64) ×ˢ allBox (t^104)).filter fun x =>
    ∃ (_ : Fact x.1.Prime) (_ : Fact x.2.Prime), Good (k t) x.1 x.2

theorem mem {t p q : ℕ} : (p,q) ∈ pairs t ↔
    ∃ (_ : Fact p.Prime) (_ : Fact q.Prime), t^64 < p ∧ p ≤ 2*t^64 ∧
      t^104 < q ∧ q ≤ 2*t^104 ∧ p%4 = 3 ∧ Good (k t) p q := by
  constructor
  · intro h
    obtain ⟨b,hp,hq,good⟩ := mem_filter.mp h
    obtain ⟨left,right⟩ := mem_product.mp b
    obtain ⟨lp,_,mod⟩ := mem_filter.mp left
    obtain ⟨lo,hi⟩ := mem_Ioc.mp lp
    obtain ⟨gt,le⟩ := mem_Ioc.mp (mem_filter.mp right).1
    exact ⟨hp,hq,lo,hi,gt,le,mod,good⟩
  rintro ⟨hp,hq,lo,hi,gt,le,mod,good⟩
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,hp.out,mod⟩,
     mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,le⟩,hq.out⟩⟩,hp,hq,good⟩

theorem budget {t p : ℕ} (big : 2048 ≤ t) (hi : p ≤ 2*t^64) :
    49*(12*(k t+1)^2*p) ≤ 24*t^100 := by
  have h := Nat.le_self_pow (by decide : 18 ≠ 0) t
  have u : 7*(k t+1) ≤ t^18 := by unfold k; omega
  calc
    _ = 12*(7*(k t+1))^2*p := by ring
    _ ≤ 12*(t^18)^2*(2*t^64) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u 2)) hi
    _ = _ := by ring

#print axioms mem
#print axioms budget

end
end Proofs.Beal.VariableOrbitShiftPairs
