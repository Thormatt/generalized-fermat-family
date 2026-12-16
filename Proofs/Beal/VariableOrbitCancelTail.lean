module

public import Proofs.Beal.VariableOrbitCancelInterval
public import Proofs.Beal.VariableOrbitPlaneBox
public import Proofs.Beal.VariableOrbitBridgeDiscard
public import Proofs.Beal.VariableOrbitNearDivisors
import Mathlib.Tactic

/-! # Large orders for almost all prime pairs in two prescribed progressions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelTail
noncomputable section

open Filter Finset
open scoped Classical Topology
open VariableOrbitPlaneBox (primes space)
open VariableOrbitNearRoot (u large scale)
set_option maxHeartbeats 1500000

/-- A finite estimate uniform in both sets of primes. -/
theorem rate {X v : ℕ} (big : 2≤v) (cap : v^32 ≤ X)
    (few : ∀ d : ℕ, d ≤ X → d.divisors.card ≤ v)
    (P Q : Finset ℕ) (pl : ∀ p ∈ P, p.Prime ∧ p ≤ X) (qr : ∀ q ∈ Q, q.Prime ∧ q ≤ X)
    (lc : X ≤ v*P.card) (rc : X ≤ v*Q.card) :
    v * #{x ∈ P ×ˢ Q | ¬Wide X v x.1 x.2} ≤ 2*(P ×ˢ Q).card := by
  have pos : 0 < v := by omega
  let B := {p ∈ P | v^2*p < X}
  let T := {x ∈ P ×ˢ Q | X ≤ v^2*x.1 ∧ ¬Wide X v x.1 x.2}
  have sub : B ⊆ Icc 1 (X/v^2) := by
    intro p hp
    obtain ⟨m,h⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(pl p m).1.pos,
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact h.le)⟩
  have small : v*B.card ≤ P.card := by
    have b : B.card ≤ X/v^2 := (card_le_card sub).trans (by simp [Nat.card_Icc])
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [←mul_assoc,←sq,mul_comm]
    exact ((Nat.le_div_iff_mul_le (by positivity)).mp b).trans lc
  have part : v*T.card ≤ P.card*Q.card := by
    unfold T
    rw [VariableOrbitBridgeDiscard.rows,mul_sum]
    calc
      _ ≤ ∑ _p ∈ P, Q.card := by
        apply sum_le_sum
        intro p mem
        obtain ⟨pr,hi⟩ := pl p mem
        let _ : Fact p.Prime := ⟨pr⟩
        by_cases ok : X ≤ v^2*p
        · have h := VariableOrbitCancelInterval.bound big cap ok hi
            (few _ ((Nat.sub_le p 1).trans hi)) Q qr
          apply Nat.le_of_mul_le_mul_left _ pos
          rw [←mul_assoc,←sq]
          simpa only [ok,true_and] using h.trans rc
        · simp [ok]
      _ = _ := by rw [sum_const,smul_eq_mul]
  have cover : {x ∈ P ×ˢ Q | ¬Wide X v x.1 x.2} ⊆ (B ×ˢ Q) ∪ T := by
    intro x hx
    obtain ⟨mem,bad⟩ := mem_filter.mp hx
    obtain ⟨a,b⟩ := mem_product.mp mem
    rcases lt_or_ge (v^2*x.1) X with cut|cut
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨a,cut⟩,b⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem,cut,bad⟩)
  refine (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le _ _))).trans ?_
  rw [card_product,card_product,mul_add,←mul_assoc,two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ small) part

theorem bound {M N s r : ℕ} [NeZero M] [NeZero N] (K : ℕ) (pos : 32 ≤ K)
    (left : s.Coprime M) (right : r.Coprime N) :
    Tendsto (fun X => (#{x ∈ space M N s r X | ¬Wide X (u K X) x.1 x.2}:ℝ) /
      (space M N s r X).card) atTop (𝓝 0) := by
  have kp : 0<K := by omega
  have lim : Tendsto (fun X => 2/(u K X:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (large K kp))
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ lim
  filter_upwards [scale K kp,(large K kp).eventually (eventually_ge_atTop 2),
    (large K kp).eventually (VariableOrbitNearDivisors.power (2*K)),
    VariableOrbitPlaneBox.all K kp left,VariableOrbitPlaneBox.all K kp right,
    eventually_gt_atTop 0] with X sc big few lc rc xp
  have cap := (Nat.pow_le_pow_right (by omega : 0 < u K X) pos).trans sc.1
  have h := rate big cap (fun d hd => few d (by have := sc.2; omega))
    (primes M s X) (primes N r X)
    (fun _ m => let a := VariableOrbitPlaneBox.mem.mp m; ⟨a.1,a.2.1⟩)
    (fun _ m => let a := VariableOrbitPlaneBox.mem.mp m; ⟨a.1,a.2.1⟩) lc rc
  have lp : 0 < (primes M s X).card := Nat.pos_of_ne_zero fun e => by
    rw [e,mul_zero] at lc
    omega
  have rp : 0 < (primes N r X).card := Nat.pos_of_ne_zero fun e => by
    rw [e,mul_zero] at rc
    omega
  have total : 0 < (space M N s r X).card := by rw [space,card_product];positivity
  apply (div_le_div_iff₀ (by exact_mod_cast total) (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast h

#print axioms rate
#print axioms bound

end
end Proofs.Beal.VariableOrbitCancelTail
