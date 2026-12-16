module

public import Proofs.Beal.VariableOrbitOddMomentThree
public import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-! # Infinitely many prime conductors with the initial congruence at three -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentInfinite
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddReady (Cross)

theorem progression :
    Set.Infinite {p : ℕ | p.Prime ∧ p%6=5 ∧ Cross p 3} := by
  apply (Nat.infinite_setOfPred_prime_and_modEq (q:=6) (a:=5) (by decide) (by decide)).mono
  intro p h
  obtain ⟨prime,hres⟩ := h
  have res : p%6=5 := hres
  let _ : Fact p.Prime := ⟨prime⟩
  exact ⟨prime,res,VariableOrbitOddMomentThree.slope res⟩

theorem infinite :
    Set.Infinite {p : ℕ | p.Prime ∧ 3 < p ∧
      ∀ a b c : ℤ, Int.gcd (Int.gcd a b) c=1 → a^p+b^p=c^3 → c≠0 →
        VariableSlope.crossDifference 3 a b = 0} := by
  apply progression.mono
  intro p h
  obtain ⟨prime,res,h⟩ := h
  exact ⟨prime,by omega,fun _ _ _ => h⟩

#print axioms progression
#print axioms infinite

end
end Proofs.Beal.VariableOrbitOddMomentInfinite
