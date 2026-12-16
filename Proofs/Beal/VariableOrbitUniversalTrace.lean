module

public import Proofs.Beal.VariableOrbitUniversalJoin
import Mathlib.Tactic

/-! # Detect the signed trace in the same polynomial test -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalTrace
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset Polynomial
open VariableOrbitUniversalJoin (J modulus)
open VariableOrbitUniversalCyclotomic (Visible)
open VariableOrbitJacobiAxisFold (score)
open VariableOrbitProgressionFamily (Linear)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "d₀" => orderOf (q:ZMod p)

def axis (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : ZMod q :=
  1-∏ y : ZMod p, (1-score q (orderOf (q:ZMod p)) y ^ (q-1))

theorem unit (w : ∃ y : ZMod p, score q d₀ y≠0) : axis p q=1 := by
  obtain ⟨y,e⟩ := w
  rw [axis,prod_eq_zero (mem_univ y) (by rw [ZMod.pow_card_sub_one_eq_one e,sub_self]),sub_zero]

theorem zero (w : ¬∃ y : ZMod p, score q d₀ y≠0) : axis p q=0 := by
  push Not at w
  simp [axis,w,Nat.sub_pos_of_lt hq.out.one_lt |>.ne']

def test (q : ℕ) [Fact q.Prime] (g : U) : (ZMod q)[X] := C (axis p q)*J q g

def Pass (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  ∃ g : (ZMod p)ˣ, normalize (EuclideanDomain.gcd (test q g) (modulus p q)) = 1

variable (h : VariableAwayFields.Range p q) (odd : Odd q)

theorem gcd_criterion (g : U) :
    normalize (EuclideanDomain.gcd (test q g) (modulus p q)) = 1 ↔
    ((orderOf g=p-1 ∧ Linear p q) ∧ Visible h odd) ∧ ∃ y : ZMod p, score q d₀ y≠0 := by
  rw [normalize_eq_one,EuclideanDomain.gcd_isUnit_iff,test]
  by_cases a : ∃ y : ZMod p, score q d₀ y≠0
  · rw [unit a,C_1,one_mul,VariableOrbitUniversalJoin.criterion h odd,and_iff_left a]
  rw [zero a,C_0,zero_mul,isCoprime_zero_left,iff_false_intro a,and_false,iff_false]
  intro bad
  have u := bad.map (evalRingHom (1:Q))
  simp [modulus] at u

theorem exact_test :
    Pass p q ↔ (Linear p q ∧ Visible h odd) ∧ ∃ y : ZMod p, score q d₀ y≠0 := by
  constructor
  · rintro ⟨g,e⟩
    obtain ⟨⟨⟨_,l⟩,v⟩,a⟩ := (gcd_criterion h odd g).mp e
    exact ⟨⟨l,v⟩,a⟩
  rintro ⟨⟨l,v⟩,a⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=U)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  exact ⟨g,(gcd_criterion h odd g).mpr ⟨⟨⟨hg,l⟩,v⟩,a⟩⟩

#print axioms unit
#print axioms zero
#print axioms gcd_criterion
#print axioms exact_test

end
end Proofs.Beal.VariableOrbitUniversalTrace
