module

public import Proofs.Beal.VariableOrbitRoomSafeSmall
public import Proofs.Beal.VariableOrbitRoomSafeMiddle
import Mathlib.Tactic

/-! # Exclusion of constant samples and scalar multiples of the quadratic character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeSamples
open VariableOrbitRoomSafeFloor

variable {p q j : ℕ} [Fact q.Prime]

theorem constant (big : 32<p) (large : 7≤q) (lt : q<2*p)
    (co : Nat.gcd (p-1) (q-1) = 2) (c : ZMod q) :
    ¬ ∀ k : ℕ, 1≤k → k<p → sample p q j k = c := by
  rcases VariableOrbitRoomSafeSmall.cases big large lt co with l|⟨le,short⟩
  · exact VariableOrbitRoomSafeSmall.constant large l c
  exact VariableOrbitRoomSafeMiddle.constant big le.le short c

theorem real (big : 32<p) (large : 7≤q) (lt : q<2*p)
    (co : Nat.gcd (p-1) (q-1) = 2) (c : ZMod q) :
    ¬ ∀ k : ℕ, 1≤k → k<p → sample p q (q-2) k = c :=
  constant big large lt co c

theorem mixed [Fact p.Prime] (big : 32<p) (large : 7≤q) (lt : q<2*p)
    (co : Nat.gcd (p-1) (q-1) = 2) (jp : 0<j) (c : ZMod q) :
    ¬ ∀ k : ℕ, 1≤k → k<p → sample p q j k = (legendreSym p (k:ℤ):ZMod q)*c := by
  rcases VariableOrbitRoomSafeSmall.cases big large lt co with l|⟨le,short⟩
  · exact VariableOrbitRoomSafeSmall.mixed large l c
  exact VariableOrbitRoomSafeMiddle.mixed big le.le short jp c

#print axioms constant
#print axioms real
#print axioms mixed

end Proofs.Beal.VariableOrbitRoomSafeSamples
