module

public import Proofs.Beal.VariableOrbitBridgeFermat
import Mathlib.Tactic

/-! # A uniform count for every affine line in the Fermat quotient -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeLine
open Finset VariableOrbitBridgeCollisions VariableOrbitBridgeFermat
set_option maxHeartbeats 1300000

variable {q t X Y V : ℕ} [hq : Fact q.Prime] {S : Finset ℕ}

/-- The first factor of a collision has only #S choices, so cancel it
before estimating the cubic inequality. -/
theorem estimate (thin : 4*X < q) (short : Y < q) (height : X^2 ≤ q*Y)
    (divisors : ∀ n : ℕ, 0 < n → n ≤ X^2 → n.divisors.card ≤ V)
    (prime : ∀ a ∈ S, a.Prime) (bounds : ∀ a ∈ S, a ≤ X)
    {c : ZMod q} (line : ∀ a ∈ S, OnLine c a) :
    S.card^3 ≤ q * (2*S.card + (2*Y+1)*(2*V)) := by
  rcases eq_zero_or_pos S.card with h|h
  · simp [h]
  have sizes (a : ℕ) (ha : a ∈ S) : 0 < a ∧ a ≤ X := ⟨(prime _ ha).pos, bounds _ ha⟩
  have le := upper hq.out.pos prime bounds height divisors
    (nonzero thin short height sizes line) (rigid thin short height sizes line)
  apply Nat.le_of_mul_le_mul_left _ h
  calc
    _ = S.card^4 := (pow_succ' _ 3).symm
    _ ≤ q * (collisions q S).card := lower S q
    _ ≤ q * (2*S.card^2 + S.card*(2*Y+1)*(2*V)) := Nat.mul_le_mul_left _ le
    _ = _ := by ring

private theorem solve {N : ℕ} (big : 72 ≤ t)
    (ineq : N^3 ≤ 4*(t^104*N) + 36*t^161) : N ≤ t^54 := by
  by_contra! lt
  have left : 8*(t^104*N) < N^3 := calc
    _ = 8*t^104*N := (mul_assoc _ _ _).symm
    _ ≤ t^4*t^104*N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show 8 ≤ t^4 from (by omega : 8 ≤ t).trans (Nat.le_self_pow (by decide) _)))
    _ = (t^54)^2*N := by rw [←pow_add, ←pow_mul]
    _ < N^2*N := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left lt (by decide)) (by omega)
    _ = N^3 := (pow_succ _ 2).symm
  have right : 72*t^161 < N^3 := calc
    _ ≤ t*t^161 := Nat.mul_le_mul_right _ big
    _ = (t^54)^3 := by rw [←pow_succ', ←pow_mul]
    _ < N^3 := Nat.pow_lt_pow_left lt (by decide)
  omega

/-- Only the upper limit on the small primes is needed. -/
theorem bound (large : 4*256^16 ≤ t) (lo : t^104 < q) (hi : q ≤ 2*t^104)
    (prime : ∀ a ∈ S, a.Prime) (bounds : ∀ a ∈ S, a ≤ 2*t^64)
    {c : ZMod q} (line : ∀ a ∈ S, OnLine c a) : S.card ≤ t^54 := by
  have big : 72 ≤ t := le_trans (by decide) large
  have thin : 4*(2*t^64) < q := calc
    _ = 8*t^64 := by ring
    _ ≤ t^40*t^64 := Nat.mul_le_mul_right _
      ((by omega : 8 ≤ t).trans (Nat.le_self_pow (by decide) _))
    _ = t^104 := by rw [←pow_add]
    _ < q := lo
  have short : 4*t^24 < q := calc
    _ ≤ t^80*t^24 := Nat.mul_le_mul_right _
      ((by omega : 4 ≤ t).trans (Nat.le_self_pow (by decide) _))
    _ = t^104 := by rw [←pow_add]
    _ < q := lo
  have height : (2*t^64)^2 ≤ q*(4*t^24) := calc
    _ = t^104*(4*t^24) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ lo.le
  have le := estimate thin short height
    (fun _ hn hs => VariableOrbitBridgeDivisors.translated large hn hs) prime bounds line
  apply solve big
  have one : 1 ≤ t^24 := one_le_pow₀ (by omega)
  calc
    _ ≤ _ := le
    _ ≤ 2*t^104 * (2*S.card + (9*t^24)*(2*t^33)) :=
      Nat.mul_le_mul hi (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    _ = _ := by ring

#print axioms estimate
#print axioms bound
end Proofs.Beal.VariableOrbitBridgeLine
