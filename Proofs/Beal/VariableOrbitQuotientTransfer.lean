module

public import Proofs.Beal.VariableOrbitWordBlock
import Mathlib.Tactic

/-! # A finite progression test after passing to any local quotient -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitQuotientTransfer
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitWordMoment (moment)
open VariableOrbitWordTransfer (word)
open VariableOrbitDefectAverage (Weights)
open VariableOrbitPairTransfer (Branch)
open VariableOrbitCubicTransfer (Detects)

/-- Check the two moments on a chain, or close the orbit to remove the second. -/
def Valid (p q n : ℕ) (u : List (ℕ × ℤ)) : Prop :=
  (q:ℤ) ∣ (u.map Prod.snd).sum ∧
    (((∀ t ∈ u, t.1≤n) ∧ (q:ℤ) ∣ moment u) ∨
    (0<n ∧ Nat.Coprime (2^n-1) q ∧ (2^n ≡ 1 [MOD p] ∨ 2^n+1 ≡ 0 [MOD p])))

variable {G F : Type*} [CommGroup G] [CommGroup F] {q p n : ℕ} [Fact q.Prime]

abbrev reduce (f : G →* F) (B : Subgroup F) := (QuotientGroup.mk' B).comp f

theorem stable (f : G →* F) (S : G →* G) (B : Subgroup F)
    (st : ∀ x, f x ∈ B → f (S x) ∈ B) (x : G) (h : reduce f B x=1) :
    reduce f B (S x)=1 :=
  (QuotientGroup.eq_one_iff _).mpr (st x ((QuotientGroup.eq_one_iff _).mp h))

theorem excluded (R : G →* G) (P : Subgroup G) (J S τ : G →* G)
    (f : G →* F) (B : Subgroup F) {r l a b : ℕ} {h d : G}
    (presR : ∀ z ∈ P, R z ∈ P) (jr : Function.Commute J R) (sr : Function.Commute S R)
    (conj : ∀ z, τ (R z)=R (τ^[r] z)) (cop : r.Coprime q)
    (odd : Nat.Coprime 2 q) (tors : ∀ z : G, z^q=1)
    (br : Branch R h d) (fixed : τ d=d)
    (period : (2^n ≡ 1 [MOD p] ∨ 2^n+1 ≡ 0 [MOD p]) → R^[n] h=h)
    {u : List (ℕ × ℤ)} (valid : Valid p q n u)
    (det : Detects τ J S (reduce f B) (· ∈ P) b (word R h u))
    (w : Weights q l a b)
    (order : ∀ z, S^[l] z=z) (pres : ∀ z ∈ P, S z ∈ P) (comm : Function.Commute J S)
    (twist : ∀ z, τ (S z)=S (τ^[b] z))
    (st : ∀ z, f z ∈ B → f (S z) ∈ B)
    {x : G} (hx : x ∈ P) (sign : S (x*J x)=x*J x) (base : S d=d)
    {k : ℤ} (hk : ¬(q:ℤ) ∣ k) (eq : τ x/x=d^k)
    (lines : ∀ i < n, ∃ k : ℤ, reduce f B (R^[i] x)=reduce f B (R^[i] d)^k) : False := by
  rcases valid with ⟨sum,⟨width,extra⟩|⟨pos,nonres,orb⟩⟩
  · exact VariableOrbitWordChain.obstruction R P J S τ (reduce f B) presR jr sr conj cop
      odd tors br fixed u sum width extra det w order pres comm twist (stable f S B st)
      hx sign base hk eq lines
  · exact VariableOrbitWordObstruction.obstruction R P J S τ (reduce f B) presR jr sr conj cop
      odd tors pos nonres br (period orb) fixed u sum det w order pres comm twist (stable f S B st)
      hx sign base hk eq lines

#print axioms excluded

end
end Proofs.Beal.VariableOrbitQuotientTransfer
