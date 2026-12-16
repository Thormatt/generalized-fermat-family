module

public import Proofs.Beal.VariableOrbitRoomCubicDistinct
import Mathlib.Tactic

/-! # One cross ratio for every orientation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicCross
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitRoomCubicOrient
open VariableOrbitRoomCubicDistinct (abs_delta)
open VariableOrbitRankCross (cross klein)
open VariableOrbitRankProduct (δ)

private abbrev Tuple := ℕ × ℕ × ℕ × ℕ

private def orbit (t : Tuple) (a b c d : ℕ) : Prop :=
  t = (a,b,c,d) ∨ t = (b,a,d,c) ∨ t = (c,d,a,b) ∨ t = (d,c,b,a)

private instance (t : Tuple) (a b c d : ℕ) : Decidable (orbit t a b c d) := by
  unfold orbit
  infer_instance

private def coord (i : Fin 8) (e : Fin 4) : Tuple :=
  ((x i e).natAbs,(j i e).natAbs,(k i e).natAbs,(l i e).natAbs)

private theorem patterns : ∀ i e, orbit (coord i e) 3 11 5 1 ∨
    orbit (coord i e) 4 10 6 2 ∨ orbit (coord i e) 9 5 1 7 := by
  decide +kernel

variable {F : Type*} [Field F] {p : ℕ} {w : F}

private def value (w : F) (t : Tuple) : F :=
  cross (δ (w^t.1)) (δ (w^t.2.1)) (δ (w^t.2.2.1)) (δ (w^t.2.2.2))

private theorem invariant {t : Tuple} {a b c d : ℕ} (h : orbit t a b c d) (w : F) :
    value w t = value w (a,b,c,d) := by
  have u := klein (δ (w^a)) (δ (w^b)) (δ (w^c)) (δ (w^d))
  rcases h with rfl|rfl|rfl|rfl
  · rfl
  · exact u.1
  · exact u.2.1
  · exact u.2.2

theorem denominator (hw : IsPrimitiveRoot w p) (big : 32<p) :
    w^2 * (1+(w^2)^4) ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (hw.ne_zero (by omega))) ?_
  intro zero
  apply hw.pow_ne_one_of_pos_of_lt (show (16:ℕ)≠0 by decide) (by omega)
  rw [show w^16 = ((w^2)^4)^2 by ring,eq_neg_of_add_eq_zero_right zero]
  ring

theorem common [Fact p.Prime] (hw : IsPrimitiveRoot w p) (big : 32<p)
    (i : Fin 8) (e : Fin 4) :
    cross (δ (X i e w)) (δ (J i e w)) (δ (K i e w)) (δ (L i e w)) = C w := by
  have nw := hw.ne_zero (show p≠0 by omega)
  have den {a b c d : ℕ} (bc : b≠c) (lt : b+c<p) (da : d≠a) (sm : d+a<p) :
      (δ (w^b)-δ (w^c))*(δ (w^d)-δ (w^a)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (VariableOrbitRankInfinityDistinct.distinct hw bc lt))
      (sub_ne_zero.mpr (VariableOrbitRankInfinityDistinct.distinct hw da sm))
  simp only [X,J,K,L,abs_delta]
  change value w (coord i e) = C w
  rcases patterns i e with t|t|t <;> rw [invariant t] <;> dsimp [value,cross,C]
  all_goals
    rw [div_eq_div_iff (den (by decide) (by omega) (by decide) (by omega))
      (denominator hw big)]
    unfold δ
    field_simp
    ring

#print axioms denominator
#print axioms common

end
end Proofs.Beal.VariableOrbitRoomCubicCross
