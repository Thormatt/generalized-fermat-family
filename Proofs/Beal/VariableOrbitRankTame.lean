module

public import Proofs.Beal.VariableOrbitRankBoundary
public import Proofs.Beal.VariableOrbitRankLocal
import Mathlib.Tactic

/-! # Read the tame weight of every division layer by canceling the rotation difference -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankTame
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableOrbitRankFiltration (F W)
variable {q i n m : ℕ} {G J L C A U : Type*}
  [CommGroup G] [CommGroup J] [CommGroup L] [CommGroup C] [CommGroup A] [CommGroup U]
set_option maxHeartbeats 1700000
open VariableSplitThirdChain (D D_apply D_rotate)
variable {b : ℕ} (ρ σ : J →* J) (χ : J →* U)

def block : ℕ → J → J
  | 0, _ => 1
  | n+1, x => x * ρ (block n x)

theorem telescope (b : ℕ) (x : J) : D ρ (block ρ b x) = x / ρ^[b] x := by
  induction b with
  | zero => simp [block]
  | succ b ih =>
    rw [block,map_mul,D_rotate,ih,map_div,D_apply,Function.iterate_succ_apply']
    exact div_mul_div_cancel ..

theorem commute (b : ℕ) : Function.Commute (block ρ b) (D ρ) := by
  intro x
  induction b with
  | zero => simp [block]
  | succ b ih => rw [block,block,map_mul,D_rotate,ih]

theorem evaluate (inv : ∀ x, χ (ρ x)=χ x) (b : ℕ) (x : J) :
    χ (block ρ b x) = (χ x)^b := by
  induction b with
  | zero => simp [block]
  | succ b ih => rw [block,map_mul,inv,ih,pow_succ']

theorem cross (cov : ∀ x, σ (ρ x)=ρ^[b] (σ x)) (x : J) :
    σ (D ρ x) = D ρ (block ρ b (σ x)) := by
  rw [telescope,D_apply,map_div,cov]

theorem lift (inv : ∀ x, χ (ρ x)=χ x) (cov : ∀ x, σ (ρ x)=ρ^[b] (σ x))
    (i : ℕ) (z : J) :
    ∃ y, σ ((D ρ)^[i] z) = (D ρ)^[i] y ∧ χ y = χ (σ z)^(b^i) := by
  induction i with
  | zero => exact ⟨σ z,rfl,by simp⟩
  | succ i ih =>
    obtain ⟨y,h,t⟩ := ih
    refine ⟨block ρ b y,?_,?_⟩
    · rw [Function.iterate_succ_apply',cross ρ σ cov,h,
        (commute ρ b).iterate_right i y,Function.iterate_succ_apply']
    · rw [evaluate ρ χ inv,t,←pow_mul,pow_succ]

theorem weight (inv : ∀ x, χ (ρ x)=χ x) (cov : ∀ x, σ (ρ x)=ρ^[b] (σ x))
    (inj : Function.Injective (D ρ)) (z : J) (fixed : σ ((D ρ)^[i] z) = (D ρ)^[i] z) :
    χ (σ z)^(b^i) = χ z := by
  obtain ⟨y,e,h⟩ := lift ρ σ χ inv cov i z
  rw [←h,(inj.iterate i) (e.symm.trans fixed)]

#print axioms weight

end
end Proofs.Beal.VariableOrbitRankTame
