module

public import Proofs.Beal.VariableOrbitSumNormalize
import Mathlib.Tactic

/-! # Detect the twisted image of one signed sum with arbitrary multiplier -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSumTransfer
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitWordTransfer (word word_mem)
open VariableOrbitSumDifference (twisted relation stays)
open VariableOrbitFixedAverage (Character)
open VariableOrbitCubicTransfer (Detects)
open VariableOrbitQuotientTransfer (reduce stable)

variable {G F : Type*} [CommGroup G] [CommGroup F] {q : ℕ} [Fact q.Prime]
theorem excluded (R : G →* G) (P : Subgroup G) (J S τ : G →* G)
    (f : G →* F) (B : Subgroup F) {r l a b : ℕ} {x d : G}
    (presR : ∀ z ∈ P, R z ∈ P) (jr : Function.Commute J R) (sr : Function.Commute S R)
    (conj : ∀ z, τ (R z)=R (τ^[r] z))
    (odd : Odd q) (tors : ∀ z : G, z^q=1)
    (fixed : τ d=d) (u : List (ℕ × ℤ))
    (det : Detects τ J S (reduce f B) (· ∈ P) b (word R d (twisted r u)))
    (w : Character q l a b)
    (order : ∀ z, S^[l] z=z) (pres : ∀ z ∈ P, S z ∈ P) (comm : Function.Commute J S)
    (twist : ∀ z, τ (S z)=S (τ^[b] z))
    (st : ∀ z, f z ∈ B → f (S z) ∈ B)
    {m k : ℤ} (hx : x ∈ P) (hj : J x ∈ P) (sign : x*J x=d^m)
    (jd : J d=d) (base : S d=d) (hk : ¬(q:ℤ) ∣ k) (eq : τ x/x=d^k)
    (local_sum : f (word R (x/J x) u) ∈ B) : False := by
  obtain ⟨jz,ez⟩ := VariableOrbitSumNormalize.ratio τ J sign jd fixed eq
  have prime : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : q.Prime)
  have h2 : ¬(q:ℤ) ∣ 2 := by
    exact_mod_cast ((Fact.out : q.Prime).coprime_iff_not_dvd.mp odd.coprime_two_right)
  have nonzero : ¬(q:ℤ) ∣ k*2 := fun bad => (prime.dvd_or_dvd bad).elim hk h2
  have support (i : ℕ) : R^[i] (x/J x) ∈ P := by
    induction i with
    | zero => exact P.div_mem hx hj
    | succ i ih => rw [Function.iterate_succ_apply'];exact presR _ ih
  have signed : J (word R (x/J x) u)=(word R (x/J x) u)⁻¹ := by
    rw [VariableOrbitSumDifference.apply R J jr,jz,←zpow_neg_one,
      VariableOrbitSumDifference.power,zpow_neg_one]
  have base' : S (word R d (twisted r u)) = word R d (twisted r u) := by
    rw [VariableOrbitSumDifference.apply R S sr,base]
  obtain ⟨y,hy,dy,van⟩ := VariableOrbitSumNormalize.normalize (F:=F ⧸ B)
    S w tors order τ P J pres comm twist (word_mem R P u (fun t _ => support t.1))
    signed (stays R τ conj fixed _) base' nonzero (relation R τ conj fixed ez u)
  exact det y hy.1 hy.2.1 hy.2.2 dy
    (van (reduce f B) (stable f S B st) ((QuotientGroup.eq_one_iff _).mpr local_sum))

#print axioms excluded

end
end Proofs.Beal.VariableOrbitSumTransfer
