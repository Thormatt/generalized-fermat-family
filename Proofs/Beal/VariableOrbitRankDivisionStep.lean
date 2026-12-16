module

public import Proofs.Beal.VariableOrbitRankLayers
import Mathlib.Tactic

/-! # Character differences detect the next division layer without any choice of a canonical lift -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankDivisionStep
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableOrbitRankFiltration (F W)
variable {q i n m : ℕ} {G J L C A U : Type*}
  [CommGroup G] [CommGroup J] [CommGroup L] [CommGroup C] [CommGroup A] [CommGroup U]
set_option maxHeartbeats 1700000
variable (loc : G →* L) (red : G →* C) (inc : G →* J) (D : J →* J) (χ : J →* U)

def layer (q : ℕ) (i : ℕ) : Set C :=
  {c | ∃ (x : G) (y : L) (z : J), red x=c ∧ loc x=y^q ∧ inc x=D^[i] z}

theorem nonempty (q i : ℕ) : Nonempty (layer loc red inc D q i) :=
  ⟨⟨1,1,1,1,map_one _,by rw [map_one,one_pow],by rw [map_one,iterate_map_one]⟩⟩

def Eligible (q i : ℕ) (V : Set U) : Prop :=
  ∀ (x : G) (y : L) (z : J), loc x=y^q → inc x=D^[i] z → χ z ∈ V

theorem embed (div : ∀ z, χ z=1 → ∃ a, z=D a)
    (V : Set U) (ok : Eligible loc inc D χ q i V) :
    Nonempty (layer loc red inc D q i ↪ V × layer loc red inc D q (i+1)) := by
  let S := layer loc red inc D q i
  let _ : Nonempty S := nonempty loc red inc D q i
  have rep (s : S) : ∃ (x : G) (y : L) (z : J), red x=s.val ∧ loc x=y^q ∧ inc x=D^[i] z :=
    s.property
  choose x y z h l a using rep
  let f (s : S) : V := ⟨χ (z s),ok _ _ _ (l s) (a s)⟩
  refine VariableOrbitRankLayers.fiber f (fun s => s.val) Subtype.val_injective _ ?_
  intro s t eqn
  have same : χ (z s) = χ (z t) := congrArg Subtype.val eqn
  obtain ⟨u,e⟩ := div (z s / z t) (by rw [map_div,same,div_self'])
  refine ⟨x s / x t,y s / y t,u,?_,?_,?_⟩
  · rw [map_div,h,h]
  · rw [map_div,l,l,div_pow]
  · rw [map_div,a,a,←iterate_map_div,e,Function.iterate_succ_apply]

#print axioms embed

end
end Proofs.Beal.VariableOrbitRankDivisionStep
