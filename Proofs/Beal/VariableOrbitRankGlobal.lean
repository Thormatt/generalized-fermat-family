module

public import Proofs.Beal.VariableOrbitRankEligible
import Mathlib.Tactic

/-! # One finite negative radical group bounds every depth of the global first kernel -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankGlobal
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

open VariableOrbitRankEligible (Data)

variable (d : Data G J L C U H) {τ : U →* U} {B : Subgroup U}

structure Division (q : ℕ) : Prop where
  inc_inj : Function.Injective d.inc
  full : ∀ z, d.σ z=z → ∃ x, z=d.inc x
  kill : ∀ x, d.red x ^ q=1
  norm : ∀ z, ∏ i ∈ range q, d.ρ^[i] z = 1
  divide : ∀ z, d.χ z=1 → ∃ w, z=D d.ρ w

theorem bound [Fact q.Prime] (a : d.Compatible q b τ B) (g : Division d q)
    (fin : Finite (both τ B)) :
    Finite (F q d.loc d.red 1) ∧ Nat.card (F q d.loc d.red 1) ≤ Nat.card (both τ B) := by
  have sat := VariableOrbitRankBoundary.saturated d.red d.inc d.σ a.fixed g.full g.inc_inj
    (VariableOrbitRankLocal.power q d.ρ g.norm a.inject) g.kill
  have im (z : J) : ∃ y, (D d.ρ)^[q-1] z=y^q :=
    (VariableOrbitRankLocal.image q d.ρ g.norm _).mpr ⟨z,rfl⟩
  have f := VariableOrbitRankPool.finite d.T (both τ B) fin q b
  obtain ⟨ft,card⟩ := VariableOrbitRankBoundary.bound d.loc d.red d.inc (D d.ρ)
    d.χ sat im g.divide (V d.T (both τ B) q b) (fun i _ => f i) (d.eligible a)
  exact ⟨ft,card.trans (VariableOrbitRankPool.count d.T (both τ B) a.primitive a.ann fin)⟩

theorem endpoint [Fact q.Prime] (a : d.Compatible q b τ B) (g : Division d q)
    (fin : Finite (both τ B)) (ψ : L →* A)
    (inj : Function.Injective (fun y : L => y^q))
    (ker : ∀ x, d.red x=1 → ∃ z, x=z^q)
    (zero : ∀ x, ψ (d.loc x)=1) (ann : ∀ y, ψ y ^ q=1) (m : ℕ) :
    Finite (W q d.loc ψ m) ∧ Nat.card (W q d.loc ψ m) ≤ Nat.card (both τ B) := by
  obtain ⟨f,h⟩ := bound d a g fin
  exact ⟨VariableOrbitRankEndpoint.finite d.loc d.red ψ inj ker zero ann m,
    (VariableOrbitRankEndpoint.card d.loc d.red ψ inj ker zero ann m).trans h⟩

#print axioms bound
#print axioms endpoint

end
end Proofs.Beal.VariableOrbitRankGlobal
