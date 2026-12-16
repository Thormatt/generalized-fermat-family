module

public import Proofs.Beal.VariableOrbitPlaneBox
public import Proofs.Beal.VariableOrbitBridgeDiscard
import Mathlib.Tactic

/-! # Removing the small coordinates in a square of prime pairs -/

@[expose] public section

namespace Proofs.Beal.VariableOrbitPlaneThin

def Clean (p q : ℕ) : Prop :=
  7≤p ∧ 7≤q ∧ p≠q ∧ 12*q+9*p≤p^2 ∧ 12*p+9*q≤q^2 ∧ q%p≠1 ∧ p%q≠1

end Proofs.Beal.VariableOrbitPlaneThin

namespace Proofs.Beal.VariableOrbitPlaneStrip

open Finset
open VariableOrbitPlaneThin (Clean)
open VariableOrbitBridgeDiscard (columns_le)

variable {p q X : ℕ}

theorem large (le : p≤X) (hi : q≤X) (lo : 5*(X.sqrt+1)<p) :
    7≤p ∧ 12*q+9*p≤p^2 := by
  have root : 1 ≤ X.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1 ≤ X by omega))
  have sq : X < (X.sqrt+1)^2 := Nat.lt_succ_sqrt' _
  have cap := Nat.pow_le_pow_left lo.le 2
  constructor
  · omega
  · nlinarith

theorem clean (le : p≤X) (hi : q≤X)
    (lp : 5*(X.sqrt+1)<p) (lq : 5*(X.sqrt+1)<q)
    (ne : p≠q) (left : q%p≠1) (right : p%q≠1) : Clean p q := by
  obtain ⟨a,b⟩ := large le hi lp
  obtain ⟨c,d⟩ := large hi le lq
  exact ⟨a,c,ne,b,d,left,right⟩

theorem strip (X : ℕ) (P Q : Finset ℕ) :
    #{x ∈ P ×ˢ Q | x.1 ≤ 5*(X.sqrt+1)} ≤ Q.card * (6*(X.sqrt+1)) := by
  apply columns_le
  intro q _
  have sub : {p ∈ P | p ≤ 5*(X.sqrt+1)} ⊆ range (5*(X.sqrt+1)+1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  exact (card_le_card sub).trans (by rw [card_range]; omega)

#print axioms large
#print axioms clean
#print axioms strip

end Proofs.Beal.VariableOrbitPlaneStrip
