module

public import Proofs.Beal.VariableOrbitShiftPairs
public import Mathlib.GroupTheory.Exponent
import Mathlib.Tactic

/-! # Selected prime pairs with an extended interval of Bernoulli degrees -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassPairs
noncomputable section

open Finset
open scoped Classical
open VariableOrbitReverseRange (Initial)

def Good (p t : ℕ) : Prop := p-1 ≤ t * Monoid.exponent (ZMod (p-1))ˣ

def pairs (t : ℕ) : Finset (ℕ × ℕ) :=
  (VariableOrbitShiftPairs.pairs t).filter fun x =>
    Good x.1 t ∧ ∃ (_ : Fact x.1.Prime) (_ : Fact x.2.Prime), Initial x.1 x.2 (2*t^45+1)

theorem mem {t p q : ℕ} : (p,q) ∈ pairs t ↔
    (p,q) ∈ VariableOrbitShiftPairs.pairs t ∧ Good p t ∧
      ∃ (_ : Fact p.Prime) (_ : Fact q.Prime), Initial p q (2*t^45+1) :=
  mem_filter

theorem data {t p q : ℕ} (h : (p,q) ∈ pairs t) :
    ∃ (_ : Fact p.Prime) (_ : Fact q.Prime), t^64 < p ∧ p ≤ 2*t^64 ∧
      t^104 < q ∧ q ≤ 2*t^104 ∧ p%4 = 3 ∧ Good p t ∧
      VariableOrbitShiftPairs.Good (t^45) p q := by
  obtain ⟨prev,good,hp,hq,init⟩ := mem.mp h
  obtain ⟨_,_,lo,hi,gt,le,cls,odd,full,_⟩ := VariableOrbitShiftPairs.mem.mp prev
  exact ⟨hp,hq,lo,hi,gt,le,cls,good,odd,full,init⟩

theorem small {t q : ℕ} (big : 3≤t) (gt : t^104<q) : 2*t^45+1<q := by
  apply lt_of_le_of_lt _ gt
  have pos : 0<t^45 := by positivity
  calc
    _ ≤ 3*t^45 := by omega
    _ ≤ t^59*t^45 := Nat.mul_le_mul_right _ (big.trans (Nat.le_self_pow (by decide) t))
    _ = _ := by ring

#print axioms mem
#print axioms data
#print axioms small

end
end Proofs.Beal.VariableOrbitMassPairs
