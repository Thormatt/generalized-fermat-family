module

public import Proofs.Beal.VariableOrbitPlaneCut
public import Proofs.Beal.VariableOrbitPlaneOrder
public import Proofs.Beal.VariableOrbitPlaneSegment
public import Proofs.Beal.VariableOrbitNearRoot
public import Proofs.Beal.VariableOrbitMassPairs
import Mathlib.Tactic

/-! # The total number of partners lost at one conductor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneLoss
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical
open VariableOrbitNearRoot (u large scale)
open VariableOrbitPlaneCut (k upper small margin)
open VariableOrbitMassPairs (Good)
open VariableOrbitReverseRange (Initial)
variable {p X v D : ℕ}

theorem budget (big : 2≤v) (h : v^32≤X) (few : D≤v) :
    v^5*(8*(k X v+1)^2*v^8*D) ≤ 32*X := by
  calc
    _ ≤ v^5*(8*(k X v+1)^2*v^8*v) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ few)
    _ = 8*((k X v+1)*v^7)^2 := by ring
    _ ≤ 8*(2*Nat.sqrt X)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (upper big h) 2)
    _ = 32*(Nat.sqrt X)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' X)

theorem count [Fact p.Prime] (big : 2≤v) (h : v^32≤X)
    (few : ∀ d : ℕ, d ≤ X → d.divisors.card ≤ v)
    (gt : 2<p) (le : p≤X) (good : Good p v) (S : Finset ℕ)
    (rangeS : ∀ q ∈ S, q.Prime ∧ q ≤ X) :
    v^5 * #{q ∈ S | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k X v+1)} ≤ 38*X := by
  let B := {q ∈ S | v^8 * orderOf ((q:ℕ) : ZMod (p-1)) < p-1}
  let C := Finset.range (Nat.sqrt X+1) ∪ {p}
  let T := S \ (B ∪ C)
  let F := fun q : ℕ => ∃ _ : Fact q.Prime, ¬ Initial p q (2*k X v+1)
  have b : v^5 * B.card ≤ 3*X :=
    (Nat.mul_le_mul_right B.card (Nat.pow_le_pow_right (by omega : 0<v) (by decide : 5≤6))).trans
      (VariableOrbitPlaneOrder.bound (n:=p-1) (by omega) (by omega) big h few good S rangeS)
  have middle : v^5 ≤ Nat.sqrt X :=
    (Nat.pow_le_pow_right (by omega : 0<v) (by decide : 5≤16)).trans (margin big h)
  have m : 2≤Nat.sqrt X := big.trans ((Nat.le_self_pow (by decide) v).trans middle)
  have c : v^5 * C.card ≤ 3*X := by
    have lim : C.card ≤ 3*Nat.sqrt X := by
      refine (card_union_le _ _).trans ?_
      rw [card_range,card_singleton]
      omega
    calc
      _ ≤ Nat.sqrt X * (3*Nat.sqrt X) := Nat.mul_le_mul middle lim
      _ = 3*(Nat.sqrt X)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' X)
  have clean (q : ℕ) (hq : q ∈ T) :
      Nat.sqrt X < q ∧ q≤X ∧ p≠q ∧ p-1 ≤ v^8 * orderOf (q : ZMod (p-1)) := by
    obtain ⟨s,n⟩ := Finset.mem_sdiff.mp hq
    have nc : q ∉ C := fun e => n (mem_union_right _ e)
    have nb : q ∉ B := fun e => n (mem_union_left _ e)
    have l : q ∉ Finset.range (Nat.sqrt X+1) := fun e => nc (mem_union_left _ e)
    rw [mem_range,not_lt] at l
    exact ⟨l,(rangeS q s).2,fun e => nc (mem_union_right _ (mem_singleton.mpr e.symm)),
      le_of_not_gt fun e => nb (mem_filter.mpr ⟨s,e⟩)⟩
  have cost : v^5*(T.filter F).card ≤ 32*X := by
    have lim := VariableOrbitPlaneSegment.sharp (k X v) gt le T
      (fun q hq => by
        obtain ⟨l,hi,ne,_⟩ := clean q hq
        exact ⟨m.trans_lt l,hi,(Nat.sqrt_lt'.mp l).le,ne⟩)
      (fun q hq => (small big h).trans_lt (clean q hq).1)
      (fun q hq => (clean q hq).2.2.2)
    exact (Nat.mul_le_mul_left _ lim).trans (budget big h (few _ (by omega)))
  have cover : S.filter F ⊆ (B ∪ C) ∪ T.filter F := by
    intro q hq
    obtain ⟨s,f⟩ := mem_filter.mp hq
    by_cases hin : q ∈ B ∪ C
    · exact mem_union_left _ hin
    exact mem_union_right _ (mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨s,hin⟩,f⟩)
  have split := ((card_le_card cover).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le B C) _)
  refine (Nat.mul_le_mul_left _ split).trans ?_
  rw [mul_add,mul_add]
  omega

theorem bound (K : ℕ) (pos : 32 ≤ K) : ∀ᶠ X : ℕ in atTop, ∀ p : ℕ, ∀ [Fact p.Prime],
    2 < p → p ≤ X → Good p (u K X) → ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≤ X) →
    (u K X)^4 * #{q ∈ S | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k X (u K X)+1)} ≤ X := by
  have kp : 0<K := by omega
  filter_upwards [(large K kp).eventually (eventually_ge_atTop 38),scale K kp,
    (large K kp).eventually (VariableOrbitNearDivisors.power (2*K))] with X big low few
  intro p hp gt le g S s
  have h := (Nat.pow_le_pow_right (by omega : 0<u K X) pos).trans low.1
  have sharp := count (by omega) h (fun d hd => few d (by have := low.2;omega)) gt le g S s
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<38)
  refine (Nat.mul_le_mul_right _ big).trans ?_
  rwa [← mul_assoc,← pow_succ']

#print axioms count
#print axioms bound

end
end Proofs.Beal.VariableOrbitPlaneLoss
