module

public import Proofs.Beal.VariableOrbitRankPool
import Mathlib.Tactic

/-! # Conditions on the signed character and its localization that put every layer in the radical subgroup -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankEligible
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableOrbitRankFiltration (F W)
variable {q i n m : ℕ} {G J L C A U : Type*}
  [CommGroup G] [CommGroup J] [CommGroup L] [CommGroup C] [CommGroup A] [CommGroup U]
set_option maxHeartbeats 1700000
open VariableSplitThirdChain (D)
open VariableOrbitRankSplit (both)
open VariableOrbitRankPool (V)
open VariableOrbitRankDivisionStep (Eligible)
variable {H : Type*} [CommGroup H] {b : ℕ}


structure Data (G J L C U H : Type*) [CommGroup G] [CommGroup J] [CommGroup L]
    [CommGroup C] [CommGroup U] [CommGroup H] where
  inc : G →* J
  red : G →* C
  ρ : J →* J
  σ : J →* J
  χ : J →* U
  ι : J →* L
  δ : L →* L
  T : U →* U
  R : U →* H

namespace Data
variable (d : Data G J L C U H)

def loc : G →* L := d.ι.comp d.inc

structure Compatible (q b : ℕ) (τ : U →* U) (B : Subgroup U) : Prop where
  primitive : orderOf (b:ZMod q)=q-1
  cop : b.Coprime q
  ann : ∀ u : U, u^q=1
  fixed : ∀ x, d.σ (d.inc x)=d.inc x
  zero : ∀ x, d.χ (d.inc x)=1
  rotate : ∀ z, d.χ (d.ρ z)=d.χ z
  tame : ∀ z, d.χ (d.σ z)=d.T (d.χ z)
  cross : ∀ z, d.σ (d.ρ z)=d.ρ^[b] (d.σ z)
  inject : Function.Injective (D d.ρ)
  commute : ∀ z, d.ι (D d.ρ z)=d.δ (d.ι z)
  local_inj : Function.Injective d.δ
  image : ∀ y, ∃ t, d.δ^[q-1] t=y^q
  line : ∀ z w, d.ι z=d.δ w → d.R (d.T (d.χ z))=d.R (d.χ z)
  radical : ∀ z, d.R (d.χ z)=1 → d.χ z∈B
  half : ∃ k, ∀ u, τ u=d.T^[k] u

variable {τ : U →* U} {B : Subgroup U}

theorem stable (half : ∃ k, ∀ u, τ u=d.T^[k] u)
    {u : U} (mem : u∈B) (h : d.T u=u^n) : u ∈ both τ B := by
  obtain ⟨k,e⟩ := half
  refine ⟨mem,?_⟩
  rw [e]
  clear e
  induction k with
  | zero => exact mem
  | succ k ih =>
    rw [Function.iterate_succ_apply,h,iterate_map_pow]
    exact B.pow_mem ih _

theorem eligible [Fact q.Prime] (a : d.Compatible q b τ B) (i : ℕ) (hi : i<q-1) :
    Eligible d.loc d.inc (D d.ρ) d.χ q i (V d.T (both τ B) q b i) := by
  intro x y z l e
  have fix : d.σ ((D d.ρ)^[i] z) = (D d.ρ)^[i] z := by rw [←e,a.fixed]
  have w := VariableOrbitRankTame.weight d.ρ d.σ d.χ a.rotate a.cross a.inject z fix
  rw [a.tame] at w
  have eig := VariableOrbitRankWeight.eigen a.cop d.T a.ann hi w
  refine ⟨d.stable a.half (a.radical z ?_) eig,eig⟩
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · change d.inc x=z at e
    rw [←e,a.zero,map_one]
  change d.ι (d.inc x) = y^q at l
  rw [e] at l
  obtain ⟨t,f⟩ := VariableOrbitRankWeight.loc_div d.ρ d.δ a.local_inj a.image
    d.ι a.commute hi z y l
  exact VariableOrbitRankWeight.vanish d.T d.R a.ann a.primitive hi pos w (a.line z t f)

#print axioms eligible
end Data

end
end Proofs.Beal.VariableOrbitRankEligible
