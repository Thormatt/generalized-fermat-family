module

public import Proofs.Beal.VariableOrbitRoomEightRational
public import Proofs.Beal.VariableOrbitRankRationalLower
import Mathlib.Tactic

/-! # The eight rational readings on a single twist survive with rank at least seven -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomEightRead
noncomputable section

open VariableCover (PowerClasses)
open VariableOrbitRankLeading (Reads)
open VariableOrbitRankDifference (gap)
open VariableOrbitRankFiltration (W)
open VariableAmbient VariableIntegral VariableOrbitProjectOrder VariableOrbitProjectComplete
open VariableOrbitProjectResidue (red ker)

set_option maxHeartbeats 2000000
set_option maxRecDepth 7600

variable {q : ℕ} [hq : Fact q.Prime]
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K]
    {G L A : Type*} [CommGroup G] [CommGroup L] [CommGroup A]

theorem card [Finite A] (r : A →* PowerClasses q (T q K))
    {c : K} (nz : c≠0) {v : Fin 8 → K} (ind : LinearIndependent (ZMod q) v)
    (h : ∀ j, ∃ a, Reads q (red q K) (1-xiOrder q K) (r a) (gap q c (v j))) :
    q^7 ≤ Nat.card A := by
  obtain ⟨e⟩ := VariableOrbitRankRationalImage.embed r (ker q K) (ramified q K)
    (sub_ne_zero.mpr ((primitive q K).ne_one hq.out.one_lt).symm) (gap q c) h
  have b := Nat.card_le_card_of_injective e e.injective
  rw [Module.natCard_eq_pow_finrank (K:=ZMod q), Nat.card_zmod] at b
  have d := VariableOrbitRankDifference.family q nz v ind
  rw [Fintype.card_fin] at d
  exact (Nat.pow_le_pow_right hq.out.pos (by omega : 7 ≤
    Module.finrank (ZMod q)
      (LinearMap.range ((gap q c).comp (Fintype.linearCombination (ZMod q) v))))).trans b

theorem obstruction {loc : G →* L} {ψ : L →* A} {m : ℕ}
    (low : Finite (W q loc ψ m) ∧ Nat.card (W q loc ψ m)<q^7)
    (r : A →* PowerClasses q (T q K)) {c : K} (nz : c≠0)
    {v : Fin 8 → K} (ind : LinearIndependent (ZMod q) v)
    (h : ∀ j, ∃ x y, loc x=y^(q^m) ∧
      Reads q (red q K) (1-xiOrder q K) (r (ψ y)) (gap q c (v j))) : False := by
  let _ := low.1
  refine low.2.not_ge (card (r.comp (W q loc ψ m).subtype) nz ind ?_)
  intro j
  obtain ⟨x,y,e,read⟩ := h j
  exact ⟨⟨ψ y,x,y,rfl,e⟩,read⟩

#print axioms card
#print axioms obstruction

end
end Proofs.Beal.VariableOrbitRoomEightRead
