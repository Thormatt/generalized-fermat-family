module

public import Proofs.Beal.VariableOrbitPairSparse
public import Proofs.Beal.VariableOrbitPairRatio
public import Proofs.Beal.VariableOrbitCancelSigned
import Mathlib.Tactic

/-! # Unbounded signed exclusions in arbitrary fixed classes from a positive upper proportion of late successes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairGeneral
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical Topology
open VariableOrbitPlaneBox (space primes)
open VariableOrbitPlaneEscape (Rare)
open VariableOrbitPlaneThin (Clean)
open VariableOrbitNearFraction (EarlyFail)
open VariableOrbitShiftChecklist (Range)
open VariableOrbitCancelDensity (Pass)
open VariableOrbitReverseRange (Initial)
open VariableOrbitReverseReduction (Late Shift)
open VariableOrbitShiftLong (Short)
variable {M N s r : ℕ} [NeZero M] [NeZero N] {ε : ℝ}
set_option maxHeartbeats 2100000
open VariableOrbitPairRatio (share)
open VariableOrbitPairSparse (Sound OddOrder Ready)
open VariableOrbitCancelSigned (Last)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitShiftLateLift (Divisible)
open VariableMultiples (Excluded)

theorem exclude {p q : ℕ} (laws : Laws) (ok : Sound ε p q)
    (last : Last ε p q) : Excluded p q ∧ Divisible p q := by
  obtain ⟨hp,hq,d,late⟩ := last
  let _ : Fact p.Prime := hp
  let _ : Fact q.Prime := hq
  obtain ⟨h,_,pass,_⟩ := VariableOrbitPairSparse.exact_test (p:=p) (q:=q)
    (ε:=ε) ⟨⟨hp,d⟩,ok⟩
  have ex : Excluded p q := VariableOrbitShiftTwoLaws.integer laws h (pass.mpr late)
  refine ⟨ex,?_⟩
  intro A W C x y z a b c sig e
  exact VariableMultiples.multiples ex (hp.out.odd_of_ne_two h.away.odd.ne') a b c sig e

theorem unbounded (laws : Laws) (ep : 0<ε) (left : s.Coprime M) (right : r.Coprime N)
    (freq : ¬ Rare M N s r (fun x => Last ε x.1 x.2))
    (n : ℕ) : ∃ p q : ℕ, n<p ∧ n<q ∧ p.Prime ∧ q.Prime ∧ p ≡ s [MOD M] ∧
      q ≡ r [MOD N] ∧ Excluded p q ∧ Divisible p q := by
  obtain ⟨p,q,np,nq,pr,qr,ps,qt,hit,sel⟩ :=
    VariableOrbitPlaneEscape.escape (G:=fun x => Sound ε x.1 x.2) left right freq
      (VariableOrbitPairSparse.bound ep left right) n
  exact ⟨p,q,np,nq,pr,qr,ps,qt,exclude laws sel hit⟩

#print axioms exclude
#print axioms unbounded

end
end Proofs.Beal.VariableOrbitPairGeneral
