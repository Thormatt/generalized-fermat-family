module

public import Proofs.Beal.VariableOrbitTamePlaces
import Mathlib.Tactic

/-! # One common target from two places for a twisted Kummer action -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairTransfer
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitTameNormalize VariableOrbitTamePlaces VariableOrbitCubicTransfer
open VariableOrbitDefectAverage (Weights)
variable {G F : Type*} [CommGroup G] [CommGroup F]
    (R : G →* G)

/-- Form of the normalized branch generators in the power classes. -/
def Branch (h d : G) : Prop :=
  d=(h/R h)^2 ∨ ∃ c, R c=c ∧ d=(h^2/R h)^2*c

def target (h : G) : G := ((h^2*R (R h))/(R h)^3)^2

theorem combine {h d : G} (br : Branch R h d) (A : Subgroup G)
    (hd : d ∈ A) (hR : R d ∈ A) : target R h ∈ A := by
  rcases br with e|⟨c,hc,e⟩
  · have eq : target R h = d^2/R d := by
      rw [target,e,map_pow,map_div]
      rw [←div_pow,div_pow h (R h) 2,div_div_div_eq,←pow_succ]
    rw [eq]
    exact A.div_mem (A.pow_mem hd 2) hR
  · have eq : target R h = d/R d := by
      rw [target,e,map_mul,map_pow,map_div,map_pow,hc]
      rw [mul_div_mul_right_eq_div,←div_pow,div_div_div_eq,←pow_succ']
    rw [eq]
    exact A.div_mem hd hR

variable (P : Subgroup G) (J S τ : G →* G) (f : G →* F) {q r b : ℕ}
    (stable : ∀ z ∈ P, R z ∈ P) (jr : Function.Commute J R) (sr : Function.Commute S R)
    (conj : ∀ z, τ (R z)=R (τ^[r] z)) (cop : r.Coprime q) (tors : ∀ z : G, z^q=1)
    {h d x : G} (br : Branch R h d) (fixed : τ d=d)
    (det : Detects τ J S f (· ∈ P) b (target R h))

include stable jr sr conj cop tors br fixed det

theorem pair (hx : x ∈ space P J S b) (eq : τ x/x=d)
    (zero : f x=1) (next : f (R x)=1) : False := by
  apply (outside P J S τ f b).mpr det
  exact combine R br _ ((mem P J S τ f b).mpr ⟨x,hx,zero,eq⟩)
    (rotated P J S τ f b R stable jr sr conj cop tors hx fixed eq next)

variable {l a : ℕ}

theorem two [Fact q.Prime] (w : Weights q l a b)
    (order : ∀ z, S^[l] z=z) (pres : ∀ z ∈ P, S z ∈ P) (comm : Function.Commute J S)
    (twist : ∀ z, τ (S z)=S (τ^[b] z))
    (localStable : ∀ z, f z=1 → f (S z)=1)
    (hx : x ∈ P) (sign : S (x*J x)=x*J x) (base : S d=d)
    {n : ℤ} (hn : ¬(q:ℤ) ∣ n) (eq : τ x/x=d^n)
    (one : f (S x)=f x) (second : f (S (R x))=f (R x)) : False := by
  obtain ⟨y,hy,rel,van⟩ := VariableOrbitTameNormalize.normalize (F:=F)
    P J S w tors order pres comm τ twist hx sign fixed base hn eq
  refine pair R P J S τ f stable jr sr conj cop tors br fixed det hy rel
    (van f localStable one) ?_
  change (f.comp R) y = 1
  apply van
  · intro z hz
    rw [MonoidHom.comp_apply,←sr]
    exact localStable _ hz
  · rw [MonoidHom.comp_apply,MonoidHom.comp_apply,←sr,second]

#print axioms combine
#print axioms pair
#print axioms two

end
end Proofs.Beal.VariableOrbitPairTransfer
