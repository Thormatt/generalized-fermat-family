module

public import Proofs.Beal.VariableOrbitFixedAverage
import Mathlib.Tactic

/-! # Weighted obstruction without deleting the invariant tame weight -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFixedTransfer
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitWordTransfer (word access)
open VariableOrbitFixedAverage (Character)
open VariableOrbitPairTransfer (Branch)
open VariableOrbitCubicTransfer (Detects)
open VariableOrbitQuotientTransfer (Valid reduce)
open VariableOrbitTamePlaces (differences outside)
open VariableOrbitWordObstruction (precompose)

variable {G F : Type*} [CommGroup G] [CommGroup F] {q p n : ℕ} [Fact q.Prime]

theorem excluded (R : G →* G) (P : Subgroup G) (J S τ : G →* G)
    (f : G →* F) (B : Subgroup F) {r l a b : ℕ} {h d : G}
    (presR : ∀ z ∈ P, R z ∈ P) (jr : Function.Commute J R) (sr : Function.Commute S R)
    (conj : ∀ z, τ (R z)=R (τ^[r] z)) (cop : r.Coprime q)
    (odd : Odd q) (tors : ∀ z : G, z^q=1)
    (br : Branch R h d) (fixed : τ d=d)
    (period : (2^n ≡ 1 [MOD p] ∨ 2^n+1 ≡ 0 [MOD p]) → R^[n] h=h)
    {u : List (ℕ × ℤ)} (valid : Valid p q n u)
    (det : Detects τ J S (reduce f B) (· ∈ P) b (word R h u))
    (w : Character q l a b)
    (order : ∀ z, S^[l] z=z) (pres : ∀ z ∈ P, S z ∈ P) (comm : Function.Commute J S)
    (twist : ∀ z, τ (S z)=S (τ^[b] z))
    (st : ∀ z, f z ∈ B → f (S z) ∈ B)
    {x : G} {m k : ℤ} (hx : x ∈ P) (hj : J x ∈ P) (sign : x*J x=d^m)
    (jd : J d=d) (base : S d=d) (hk : ¬(q:ℤ) ∣ k) (eq : τ x/x=d^k)
    (lines : ∀ i < n, f (R^[i] x) ∈ B ∧ f (R^[i] d) ∈ B) : False := by
  obtain ⟨y,hy,rel,van⟩ := VariableOrbitFixedAverage.normalize (F:=F ⧸ B)
    S w tors order τ odd P J pres comm twist hx hj sign jd fixed base hk eq
  have mem (i : ℕ) (lt : i<n) : R^[i] d ∈ differences P J S τ (reduce f B) b := by
    apply access R P J S τ (reduce f B) presR jr sr conj cop tors fixed rel hy
    obtain ⟨g,hg⟩ := precompose R (reduce f B) i
    rw [←hg]
    apply van
    · intro z hz
      rw [hg] at hz
      rw [hg,←sr.iterate_right i]
      exact VariableOrbitQuotientTransfer.stable f S B st _ hz
    · rw [hg]
      exact (QuotientGroup.eq_one_iff _).mpr (lines i lt).1
    · rw [hg]
      exact (QuotientGroup.eq_one_iff _).mpr (lines i lt).2
  apply (outside P J S τ (reduce f B) b).mpr det
  rcases valid with ⟨sum,⟨width,extra⟩|⟨pos,nonres,orb⟩⟩
  · exact VariableOrbitWordMoment.project R _ odd.coprime_two_left tors br mem u width sum extra
  · exact VariableOrbitWordObstruction.project R _ odd.coprime_two_left tors pos nonres br
      (period orb) mem u sum

#print axioms excluded

end
end Proofs.Beal.VariableOrbitFixedTransfer
