module

public import Proofs.Beal.VariableOrbitWordMoment
import Mathlib.Tactic

/-! # Transfer along any finite chain of compatible place maps -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitWordChain
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitPairTransfer VariableOrbitWordTransfer VariableOrbitWordMoment
open VariableOrbitTameNormalize VariableOrbitTamePlaces VariableOrbitCubicTransfer
open VariableOrbitWordObstruction (precompose)
variable {G F : Type*} [CommGroup G] [CommGroup F] (R : G →* G)
    {q n : ℕ} {h d : G}

theorem obstruction [Fact q.Prime] (P : Subgroup G) (J S τ : G →* G) (f : G →* F)
    {r l a b : ℕ} (stable : ∀ z ∈ P, R z ∈ P) (jr : Function.Commute J R)
    (sr : Function.Commute S R) (conj : ∀ z, τ (R z)=R (τ^[r] z)) (cop : r.Coprime q)
    (odd : Nat.Coprime 2 q) (tors : ∀ z : G, z^q=1)
    (br : Branch R h d) (fixed : τ d=d)
    (u : List (ℕ × ℤ)) (sum : (q:ℤ) ∣ (u.map Prod.snd).sum)
    (width : ∀ t ∈ u, t.1 ≤ n) (extra : (q:ℤ) ∣ moment u)
    (det : Detects τ J S f (· ∈ P) b (word R h u))
    (w : VariableOrbitDefectAverage.Weights q l a b)
    (order : ∀ z, S^[l] z=z) (pres : ∀ z ∈ P, S z ∈ P) (comm : Function.Commute J S)
    (twist : ∀ z, τ (S z)=S (τ^[b] z))
    (localStable : ∀ z, f z=1 → f (S z)=1)
    {x : G} (hx : x ∈ P) (sign : S (x*J x)=x*J x) (base : S d=d)
    {k : ℤ} (hk : ¬(q:ℤ) ∣ k) (eq : τ x/x=d^k)
    (lines : ∀ i < n, ∃ k : ℤ, f (R^[i] x)=f (R^[i] d)^k) : False := by
  obtain ⟨y,hy,rel,van⟩ := VariableOrbitTameNormalize.normalize (F:=F)
    P J S w tors order pres comm τ twist hx sign fixed base hk eq
  apply (outside P J S τ f b).mpr det
  refine project R _ odd tors br ?_ u width sum extra
  intro i hi
  apply access R P J S τ f stable jr sr conj cop tors fixed rel hy
  obtain ⟨g,hg⟩ := precompose R f i
  have st : ∀ z, g z=1 → g (S z)=1 := by
    intro z hz
    rw [hg] at hz
    rw [hg,←sr.iterate_right i]
    exact localStable _ hz
  rw [←hg]
  apply van g st
  apply fixed_of_line S g base st
  simp only [hg]
  exact lines i hi


#print axioms obstruction

end
end Proofs.Beal.VariableOrbitWordChain
