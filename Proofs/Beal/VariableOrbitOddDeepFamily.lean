module

public import Proofs.Beal.VariableOrbitOddDeepOrder
public import Proofs.Beal.VariableOrbitOddDeepNecessary
import Mathlib.Tactic

/-! # One variable-prime progression for the first congruence, order and all scalar tests -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepFamily
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddDeepUniform (Factors)
open VariableOrbitOddReady (Cross Data)
open VariableOrbitOddDeepDivisor (M)
open VariableOrbitOddDeepLines (Clear basic exact_set)
open VariableOrbitOddDeepOrder (Every Orders every orders)
open VariableOrbitOddDeepProgression (On Offsets offsets)
open VariableOrbitOddDeepAudit (Pass Tail Candidates Passing Ready many integer transfer)
open VariableOrbitRayReciprocity (Principal)
open VariableOrbitRayShiftScalar (fermat)
open VariableSlope (ScalarTests)
open VariableMultiples (Excluded)
variable {q c : ℕ} [hq : Fact q.Prime]

def Line (q c : ℕ) [Fact q.Prime] : Prop :=
  Offsets q c ∧ Every q c ∧ Passing q c=Candidates q c ∧ (Candidates q c).Infinite ∧ Orders q c

def Basic : Prop :=
  ∀ (q p : ℕ) [Fact q.Prime] [Fact p.Prime], 3<q → Clear q →
    ∀ C : ℕ, 0<C → C%(q-1)=1 → p+1=q*((q-1)*M q*C) → Cross p q ∧ Factors p q

def Family : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 3<q →
    ((fermat 2 q:ZMod q)≠0 ↔ ∃ c : ℕ, Line q c) ∧
    ((∃ p : ℕ, p.Prime ∧ q<p ∧ ScalarTests p q) ↔ ∃ c : ℕ, Line q c)

def Signed : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (c : ℕ), Line q c →
    (∀ (p : ℕ) [Fact p.Prime], On q c p → ∀ D : Data p q, Tail D → Excluded p q) ∧
    ((Ready q c).Infinite → {p | p∈Candidates q c ∧ Excluded p q}.Infinite)

theorem line (hl : 3<q) (nw : (fermat 2 q:ZMod q)≠0) : ∃ c, Line q c := by
  obtain ⟨c,off⟩ := offsets hl nw
  have e := every hl nw off
  have h := many hl off
  exact ⟨c,off,e,exact_set hl nw off,h,orders h e⟩

theorem example_of_line (h : Line q c) : ∃ p : ℕ, p.Prime ∧ q<p ∧ ScalarTests p q := by
  obtain ⟨p,mem⟩ := h.2.2.2.1.nonempty
  let _ : Fact p.Prime := ⟨mem.2.2.1⟩
  exact ⟨p,mem.2.2.1,mem.1,(h.2.1 p mem.2.2.2).2.1.1⟩

theorem audit : Basic ∧ Family := by
  refine ⟨fun _ _ _ _ hl cl _ pos res eq => basic hl pos res eq cl,?_⟩
  intro q pr hl
  have n : (∃ p : ℕ, p.Prime ∧ q<p ∧ ScalarTests p q) → (fermat 2 q:ZMod q)≠0 := by
    rintro ⟨_,_,_,s⟩
    exact VariableOrbitOddDeepNecessary.necessary hl s
  have w : (∃ c, Line q c) → ∃ p : ℕ, p.Prime ∧ q<p ∧ ScalarTests p q := by
    rintro ⟨_,h⟩
    exact example_of_line h
  exact ⟨⟨line hl,fun h => n (w h)⟩,⟨fun h => line hl (n h),w⟩⟩

theorem verify : (Basic ∧ Family) ∧ (Principal → Signed) := by
  refine ⟨audit,?_⟩
  intro recip q pr c h
  exact ⟨fun p _ e => integer recip (h.2.1 p e).2.1,transfer recip h.2.2.1⟩

#print axioms line
#print axioms audit
#print axioms verify

end
end Proofs.Beal.VariableOrbitOddDeepFamily
