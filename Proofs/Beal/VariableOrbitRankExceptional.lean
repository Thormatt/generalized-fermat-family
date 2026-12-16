module

public import Proofs.Beal.VariableOrbitRankPreliminary
import Mathlib.Tactic

/-! # An exact accounting of the two remaining losses at index two -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankExceptional
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open Filter Finset NumberField
open scoped Classical Topology
open VariableOrbitRankArithmetic (Preliminary Tests)
open VariableOrbitRankPreliminary (candidates)
open VariableOrbitRankAudit (count)
open VariableOrbitRankCriterion (numerator)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitUniversalAlgebra (P)
open VariableOrbitPairIndexClass (Fits)
variable {X M N s r B p q : ℕ}

local instance cyclo (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

def Pass (p q : ℕ) : Prop := ∃ (_ : Fact p.Prime) (_ : Fact q.Prime), Tests p q

def RealLoss (p q : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime) (_ : Fact q.Prime), ¬ row p q (q-1) ∣ P p q

def RankLoss (p q : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime) (_ : Fact q.Prime) (h : VariableAwayFields.Range p q),
    row p q (q-1) ∣ P p q ∧ q < count (CyclotomicField (p*q) ℚ) h

def NumeratorLoss (p q : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime) (_ : Fact q.Prime) (h : VariableAwayFields.Range p q),
    row p q (q-1) ∣ P p q ∧ q^2 ∣ numerator (CyclotomicField (p*q) ℚ) h

theorem iff_loss (hx : (p,q) ∈ candidates M N s r X) :
    ¬ Pass p q ↔ RealLoss p q ∨ RankLoss p q := by
  obtain ⟨_,hp,hq,a,_⟩ := VariableOrbitRankPreliminary.mem hx
  constructor
  · intro hn
    by_cases ok : row p q (q-1) ∣ P p q
    · refine .inr ⟨hp,hq,a.h,ok,lt_of_not_ge fun test => hn ?_⟩
      exact ⟨hp,hq,⟨a,ok,test⟩⟩
    exact .inl ⟨hp,hq,ok⟩
  rintro (⟨_,_,bad⟩|⟨_,_,_,_,bad⟩) ⟨_,_,good⟩
  · exact bad good.real
  exact bad.not_ge good.rank

theorem rank_loss (hx : (p,q) ∈ candidates M N s r X) (bad : RankLoss p q) :
    NumeratorLoss p q := by
  obtain ⟨_,hp,hq,a,_⟩ := VariableOrbitRankPreliminary.mem hx
  obtain ⟨_,_,h,d,b⟩ := bad
  refine ⟨hp,hq,h,d,?_⟩
  by_contra no
  exact b.not_ge (Tests.of_numerator a d no).rank

def rows (M N s r X : ℕ) (test : ℕ → ℕ → Prop) :=
  {x ∈ candidates M N s r X | test x.1 x.2}

theorem failures (M N s r X : ℕ) :
    rows M N s r X (fun p q => ¬ Pass p q) =
      rows M N s r X RealLoss ∪ rows M N s r X RankLoss := by
  ext ⟨p,q⟩
  simp only [rows,mem_union,mem_filter]
  by_cases hx : (p,q) ∈ candidates M N s r X
  · simp only [hx,true_and,iff_loss hx]
  simp only [hx,false_and,or_self]

theorem exact_count (M N s r X : ℕ) :
    (candidates M N s r X).card =
      (rows M N s r X Pass).card + (rows M N s r X RealLoss).card +
      (rows M N s r X RankLoss).card := by
  have dis : Disjoint (rows M N s r X RealLoss) (rows M N s r X RankLoss) := by
    apply disjoint_left.mpr
    intro x a b
    obtain ⟨_,_,no⟩ := (mem_filter.mp a).2
    obtain ⟨_,_,_,yes,_⟩ := (mem_filter.mp b).2
    exact no yes
  have e : (rows M N s r X Pass).card + (rows M N s r X (fun p q => ¬ Pass p q)).card =
      (candidates M N s r X).card :=
    by
      have add := card_filter_add_card_filter_not (s:=candidates M N s r X) (fun x => Pass x.1 x.2)
      refine Eq.trans (congrArg₂ (· + ·) (congrArg Finset.card ?_) (congrArg Finset.card ?_)) add
      · ext x; simp only [rows,mem_filter]
      · ext x; simp only [rows,mem_filter]
  rw [failures,card_union_of_disjoint dis,←add_assoc] at e
  exact e.symm

theorem upper (M N s r X : ℕ) :
    (candidates M N s r X).card ≤
      (rows M N s r X Pass).card + (rows M N s r X RealLoss).card +
      (rows M N s r X NumeratorLoss).card := by
  rw [exact_count]
  refine Nat.add_le_add_left (card_le_card ?_) _
  rintro ⟨p,q⟩ hx
  obtain ⟨h,bad⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,rank_loss h bad⟩

theorem budget [NeZero M] [NeZero N] (bp : 0<B) (left : s.Coprime M) (right : r.Coprime N)
    (fit : Fits 2 M s) :
    ∀ᶠ X : ℕ in atTop, X^(2*B-1) ≤ ((rows M N s r X Pass).card +
      (rows M N s r X RealLoss).card + (rows M N s r X NumeratorLoss).card)^B := by
  filter_upwards [VariableOrbitRankPreliminary.bound bp left right fit] with X area
  exact area.trans (Nat.pow_le_pow_left (upper M N s r X) B)

#print axioms iff_loss
#print axioms rank_loss
#print axioms failures
#print axioms exact_count
#print axioms upper
#print axioms budget

end
end Proofs.Beal.VariableOrbitRankExceptional
