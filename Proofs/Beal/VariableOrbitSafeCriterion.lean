module

public import Proofs.Beal.VariableOrbitSafeEven
public import Proofs.Beal.VariableOrbitProgressionProduct
public import Proofs.Beal.VariableOrbitProgressionParity
import Mathlib.Tactic

/-! # The signed-sum criterion for a safe prime in the progression p ≡ −1 mod q

This equivalence concerns the linear hypotheses only. The folded real
condition always holds here. Each of the remaining odd rows contributes
just its quadratic-character sum.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeCriterion
open Finset VariableOrbitProgressionConvolution
open VariableOrbitSafeParity (signed)
open VariableOrbitProgressionFamily (Linear)
open VariableOrbitProgressionMixed (weights)
noncomputable section
set_option maxHeartbeats 1500000

variable {p q r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (ord : orderOf (q:ZMod r)=r-1)
    (large : q<p) (cls : (p:ZMod q)= -1) (odd : Odd q)
include safe ro ord large cls odd

theorem real : C p q ∣ P p q :=
  VariableOrbitSafeEven.criterion safe ro ord cls odd _ (z_C large cls odd)
    (VariableOrbitSafeEven.different_C large)

theorem base : A p q ∣ M p q ↔ signed r (A p q) ≠ 0 :=
  VariableOrbitSafeOdd.criterion safe ro ord odd _ (z_A cls)
    (VariableOrbitSafeOdd.different_A odd large)

theorem mixed (t : ℕ) (lo : 1<t) (hi : t<q-1) (ev : Even t) :
    B p q t ∣ M p q ↔ signed r (B p q t) ≠ 0 :=
  VariableOrbitSafeOdd.criterion safe ro ord odd _
    (VariableOrbitProgressionParity.z_B p cls odd lo hi ev)
    (VariableOrbitSafeOdd.different_B odd large t)

theorem criterion :
    Linear p q ↔ signed r (A p q) ≠ 0 ∧
      ∀ t : ℕ, 1<t → t<q-1 → Even t → signed r (B p q t) ≠ 0 := by
  rw [VariableOrbitProgressionProduct.linear large cls odd,base safe ro ord large cls odd,
    and_iff_right (real safe ro ord large cls odd)]
  apply and_congr_right'
  constructor
  · intro f t lo hi ev
    exact (mixed safe ro ord large cls odd t lo hi ev).mp
      (f t (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,ev⟩))
  · intro f t mem
    obtain ⟨range,ev⟩ := mem_filter.mp mem
    obtain ⟨lo,hi⟩ := mem_Ico.mp range
    exact (mixed safe ro ord large cls odd t lo hi ev).mpr (f t lo hi ev)

#print axioms real
#print axioms criterion

end
end Proofs.Beal.VariableOrbitSafeCriterion
