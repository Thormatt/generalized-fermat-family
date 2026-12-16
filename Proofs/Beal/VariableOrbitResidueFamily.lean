module

public import Proofs.Beal.VariableOrbitResidueProgression
import Mathlib.Tactic

/-! # Exact determinant criterion along the full-order prime chains -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitResidueFamily
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitResidueCount (Good)
open VariableOrbitHalfAdmissible (P R S equation)
open VariableOrbitResidueCRT (Line)
open VariableOrbitResidueFermat (allowed)
open VariableOrbitProgressionSieved (Diagonal)
open VariableOrbitProgressionFamily (Linear)
open VariableOrbitProgressionDeterminant (D)
open VariableOrbitCompositeFamily (Tests)
open VariableOrbitResidueProgression (start signs)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)
variable {q b n : ℕ} [hq : Fact q.Prime] {x d : ZMod q}
    (large : 7≤q) (hx : Good x) (hd : d∈allowed x) (f : Line q b x d)
    [hs : Fact (Nat.Prime (S q b n))] [hr : Fact (Nat.Prime (R q b n))]
    [hp : Fact (Nat.Prime (P q b n))] (odd : Odd q) {g : ZMod q}
    (hg : IsPrimitiveRoot g (q-1))

include large hx f hs hr

omit hp in
theorem order : orderOf (q:ZMod (R q b n))=R q b n-1 := by
  have shape : P q b n=2*R q b n+1 := by unfold P R;ring
  have size := (f.start.trans_le (start f n))
  exact VariableOrbitResidueOrder.full large (signs f n hx) shape (s:=S q b n) rfl (by omega)

include hg

theorem linear : Linear (P q b n) q ↔ ¬ (q:ℤ) ∣ D (P q b n) odd g := by
  have shape : P q b n=2*R q b n+1 := by unfold P R;ring
  have ro : Odd (R q b n) := ⟨S q b n,by unfold R;ring⟩
  exact VariableOrbitGeneralSafe.determinant shape ro (order large hx f)
    (f.data.start.trans_le (start f n)) odd hg

include hd

theorem criterion : Tests (P q b n) q ↔
    Diagonal (P q b n) q ∧ ¬ (q:ℤ) ∣ D (P q b n) odd g := by
  rw [VariableOrbitResidueProgression.criterion large hx hd f odd,linear large hx f odd hg]

theorem integer (laws : Laws) (sieve : Diagonal (P q b n) q)
    (ok : ¬ (q:ℤ) ∣ D (P q b n) odd g) : Excluded (P q b n) q :=
  VariableOrbitCompositeFamily.integer laws ((criterion large hx hd f odd hg).mpr ⟨sieve,ok⟩)

#print axioms order
#print axioms linear
#print axioms criterion
#print axioms integer

end
end Proofs.Beal.VariableOrbitResidueFamily
