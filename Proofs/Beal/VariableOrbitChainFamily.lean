module

public import Proofs.Beal.VariableOrbitChainProgression
public import Proofs.Beal.VariableOrbitChainOrder
public import Proofs.Beal.VariableOrbitSafeFamily
import Mathlib.Tactic

/-! # Reduction on a linked prime triple to one integer determinant -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitChainFamily
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitChainAdmissible (P R S M Admissible equation)
open VariableOrbitChainProgression (Family)
open VariableOrbitProgressionExceptions (reduction)
open VariableOrbitProgressionAll (Candidate)
open VariableOrbitProgressionSieved (Diagonal)
open VariableOrbitProgressionCriterion (Pass)
open VariableOrbitProgressionFamily (Automatic Linear)
open VariableOrbitProgressionDeterminant (D)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)

variable {q b n : ℕ} [hq : Fact q.Prime] {x : ZMod (q^2)}
  (large : 7≤q) (mod : q%4=3) (red : reduction q x= -1)
  (ax : x≠ -1) (ram : x≠ -(((2:ZMod (q^2))^(q-1))^2)) (h : Family q b x)

theorem shape (q b n : ℕ) : P q b n = 2*R q b n+1 := by unfold P R;ring

theorem odd (q b n : ℕ) : Odd (R q b n) := ⟨2*S q b n,by unfold R;ring⟩

include h in
omit hq in
theorem size (n : ℕ) : q < P q b n := by
  rw [equation h.mod]
  exact lt_of_lt_of_le h.start (Nat.le_add_right _ _)

include h red in
theorem cls (n : ℕ) : (P q b n:ZMod q)= -1 := by
  rw [←map_natCast (reduction q),h.residue,red]

variable [hs : Fact (Nat.Prime (S q b n))] [hr : Fact (Nat.Prime (R q b n))]
  [hp : Fact (Nat.Prime (P q b n))]
include large red h

omit hs in
include ax ram in
theorem candidate : Candidate (P q b n) q := by
  refine ⟨(VariableOrbitSafeFamily.data (shape q b n) (odd q b n)
    (size h n) (by omega) (cls red h n)).mpr (h.trace n),?_,?_⟩
  · rwa [h.residue]
  rwa [h.residue]

include mod hs hr

omit hp in
theorem order : orderOf (q:ZMod (R q b n)) = R q b n-1 :=
  VariableOrbitChainOrder.full_auto (shape q b n) (s:=S q b n) rfl large mod (cls red h n)

variable (qo : Odd q) {g : ZMod q} (hg : IsPrimitiveRoot g (q-1))
include hg

theorem linear : Linear (P q b n) q ↔ ¬(q:ℤ) ∣ D (P q b n) qo g :=
  VariableOrbitProgressionDeterminant.criterion (shape q b n) (odd q b n)
    (size h n) (cls red h n) qo hg (order large mod red h)

theorem polynomial : Pass (P q b n) q ↔ ¬(q:ℤ) ∣ D (P q b n) qo g :=
  VariableOrbitProgressionCompressed.criterion (shape q b n) (odd q b n)
    (size h n) (cls red h n) qo hg (order large mod red h)

include ax ram

theorem sieved (laws : Laws) (sieve : Diagonal (P q b n) q)
    (test : ¬(q:ℤ) ∣ D (P q b n) qo g) : Excluded (P q b n) q :=
  VariableOrbitProgressionAll.integer laws (candidate large red ax ram h) sieve
    ((polynomial large mod red h qo hg).mpr test)

theorem integer (laws : Laws) (nw : (2:ZMod (q^2))^(q-1)≠1)
    (test : ¬(q:ℤ) ∣ D (P q b n) qo g) : Excluded (P q b n) q :=
  VariableOrbitProgressionAll.regular_two laws nw (candidate large red ax ram h)
    ((polynomial large mod red h qo hg).mpr test)

#print axioms size
#print axioms candidate
#print axioms order
#print axioms linear
#print axioms polynomial
#print axioms sieved
#print axioms integer

end
end Proofs.Beal.VariableOrbitChainFamily
