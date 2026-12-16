module

public import Proofs.Beal.VariableOrbitOddDeepCompare
public import Proofs.Beal.VariableOrbitOddDeepHalf
import Mathlib.Tactic

/-! # The parity cut forces the half-harmonic sum to vanish -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepParityEnd
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q

theorem vanish (hl : 3<q) {l a : F} (nl : l≠0) (ne : l≠1) (nm : l≠ -1)
    (cuts : ∀ t : F, t≠0 → ∃ h : ℕ, 0<h ∧ q-1∣h ∧ (h:F)=t ∧
      (h:F)*a + ∑ n ∈ Ico 1 q, (-(l^n)*(n:F)⁻¹)*
        ((↑((n*h+q-1)/q : ℕ) : F) - (1-l^((n*h+q-1)/q))/(1-l)) = 0)
    (extra : ∃ h : ℕ, 0<h ∧ q-1∣h ∧ (h:F)*2=1 ∧
      (h:F)*a + ∑ n ∈ Ico 1 q, (-(l^n)*(n:F)⁻¹)*
        ((↑((n*h+q-1)/q : ℕ) : F) - (1-(l^2)^((n*h+q-1)/q))/(1-l^2)) = 0) :
    (∑ i ∈ Ico 1 (q/2+1), (i:F)⁻¹)=0 := by
  obtain ⟨h,_,dh,t,e⟩ := extra
  have sqne : l^2≠1 := fun hs => (sq_eq_one_iff.mp hs).elim ne nm
  have z := VariableOrbitOddDeepCompare.compare hl ne nm (pow_ne_zero 2 nl) sqne
    (VariableOrbitOddDeepTransform.transform hl nl ne cuts) dh e
  rw [VariableOrbitOddDeepHalf.evaluate hl l t] at z
  have nz : l^2-l≠0 := by
    rw [sq,←mul_sub_one]
    exact mul_ne_zero nl (sub_ne_zero.mpr ne)
  exact (mul_eq_zero.mp z).resolve_left
    (mul_ne_zero nz (inv_ne_zero (VariableOrbitOddDeepSwap.two hl)))

#print axioms vanish

end
end Proofs.Beal.VariableOrbitOddDeepParityEnd
