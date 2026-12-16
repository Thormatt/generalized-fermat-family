module

public import Proofs.Beal.VariableOrbitWordRatio
import Mathlib.Tactic

/-! # A single trace-zero word for every branch on the orbit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitWordObstruction
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitPairTransfer VariableOrbitWordTransfer VariableOrbitWordRatio
open VariableOrbitTameNormalize VariableOrbitTamePlaces VariableOrbitCubicTransfer

variable {G F : Type*} [CommGroup G] [CommGroup F] (R : G →* G)
    (A : Subgroup G) {q n : ℕ} {h d : G}

theorem repeat_mem (hn : 0<n) (period : R^[n] d=d)
    (images : ∀ i < n, R^[i] d ∈ A) (j : ℕ) : R^[j] d ∈ A := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j<n
    · exact images j hj
    rw [show j=j-n+n by omega,Function.iterate_add_apply,period]
    exact ih (j-n) (by omega)

theorem periodic (br : Branch R h d) (period : R^[n] h=h) : R^[n] d=d := by
  have div (u v : G) (j : ℕ) : R^[j] (u/v)=R^[j] u/R^[j] v := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply',ih,map_div]
  have pow (u : G) (j : ℕ) : R^[j] (u^2)=(R^[j] u)^2 := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply',ih,map_pow]
  have next : R^[n] (R h)=R h := by
    rw [←Function.iterate_succ_apply,Function.iterate_succ_apply',period]
  rcases br with e|⟨c,hc,e⟩
  · rw [e,pow,div,period,next]
  · have mul (u : G) (j : ℕ) : R^[j] (u*c)=R^[j] u*c := by
      induction j with
      | zero => rfl
      | succ j ih => simp only [Function.iterate_succ_apply',ih,map_mul,hc]
    rw [e,mul,pow,div,pow,period,next]

theorem telescope (links : ∀ i, ratio R (R^[i] h) ∈ A) (j : ℕ) : R^[j] h/h ∈ A := by
  induction j with
  | zero => simp
  | succ j ih =>
    have z := A.mul_mem (A.inv_mem (links j)) ih
    rw [ratio,inv_div,div_mul_div_cancel] at z
    rwa [Function.iterate_succ_apply']

theorem balanced (links : ∀ i, ratio R (R^[i] h) ∈ A) (w : List (ℕ × ℤ)) :
    word R h w / h^((w.map Prod.snd).sum) ∈ A := by
  induction w with
  | nil => simp [word]
  | cons t w ih =>
    obtain ⟨i,c⟩ := t
    simp only [word,List.map_cons,List.sum_cons,zpow_add]
    rw [mul_div_mul_comm,←div_zpow]
    exact A.mul_mem (A.zpow_mem (telescope R A links i) c) ih

theorem project (odd : Nat.Coprime 2 q) (tors : ∀ z : G, z^q=1)
    (hn : 0<n) (cop : Nat.Coprime (2^n-1) q)
    (br : Branch R h d) (period : R^[n] h=h)
    (images : ∀ i < n, R^[i] d ∈ A) (w : List (ℕ × ℤ))
    (sum : (q:ℤ) ∣ (w.map Prod.snd).sum) : word R h w ∈ A := by
  have links (i : ℕ) : ratio R (R^[i] h) ∈ A := by
    refine recover R A odd tors cop (shift R br i) ?_ ?_
    · rw [←Function.iterate_add_apply,add_comm,Function.iterate_add_apply,period]
    · intro j _
      rw [←Function.iterate_add_apply]
      exact repeat_mem R A hn (periodic R br period) images _
  obtain ⟨k,hk⟩ := sum
  have m := balanced R A links w
  rwa [hk,zpow_mul,zpow_natCast,tors,one_zpow,div_one] at m

theorem precompose (f : G →* F) (i : ℕ) : ∃ g : G →* F, ∀ z, g z=f (R^[i] z) := by
  induction i with
  | zero => exact ⟨f,fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨g.comp R,fun z => (hg _).trans (by rw [Function.iterate_succ_apply])⟩

theorem obstruction [Fact q.Prime] (P : Subgroup G) (J S τ : G →* G) (f : G →* F)
    {r l a b : ℕ} (stable : ∀ z ∈ P, R z ∈ P) (jr : Function.Commute J R)
    (sr : Function.Commute S R) (conj : ∀ z, τ (R z)=R (τ^[r] z)) (cop : r.Coprime q)
    (odd : Nat.Coprime 2 q) (tors : ∀ z : G, z^q=1)
    (hn : 0<n) (nonres : Nat.Coprime (2^n-1) q) (br : Branch R h d)
    (period : R^[n] h=h) (fixed : τ d=d)
    (u : List (ℕ × ℤ)) (sum : (q:ℤ) ∣ (u.map Prod.snd).sum)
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
  refine project R _ odd tors hn nonres br period ?_ u sum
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

#print axioms project
#print axioms obstruction

end
end Proofs.Beal.VariableOrbitWordObstruction
