module

public import Proofs.Beal.VariableOrbitProgressionFamily
public import Proofs.Beal.VariableOrbitPrimeProgression
public import Proofs.Beal.VariableOrbitProgressionScore
public import Proofs.Beal.VariableOrbitProgressionOrder
public import Proofs.Beal.VariableOrbitProgressionBertrand
public import Proofs.Beal.VariableOrbitRayScalarTests
import Mathlib.Tactic

/-! # Infinitely many prime conductors with only the linear tests left -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionInfinite
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProgressionFamily (Automatic Linear)
open VariableOrbitRayScalarChoice (residue)
open VariableMultiples (Excluded)
variable {q : ℕ} [hq : Fact q.Prime] (large : 5≤q)
    (nw : (2:ZMod (q^2))^(q-1) ≠ 1)

def Candidate (q : ℕ) [Fact q.Prime] (p : ℕ) : Prop := ∃ _ : Fact p.Prime, Automatic p q

include large nw

theorem unbounded (n : ℕ) : ∃ (p : ℕ) (_ : Fact p.Prime),
    n < p ∧ p%8=7 ∧ (p:ZMod (q^2))=residue q ∧ Automatic p q := by
  have big : 2<q := by omega
  obtain ⟨ℓ,hℓ,lo,hi⟩ := VariableOrbitProgressionBertrand.pick large
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨p,hp,gt,lt,mod,eq,vals⟩ := VariableOrbitPrimeProgression.prime large lo hi
    (VariableOrbitRayScalarChoice.unit big) (max n (q^(q-2)))
  have mod4 : p%4=3 := by omega
  have degree := VariableOrbitProgressionOrder.odd big lt mod4
    (VariableOrbitRayScalarChoice.red big eq)
  have odd := hq.out.odd_of_ne_two big.ne'
  have size := VariableOrbitRayShiftLarge.enough odd degree (by omega)
  have axis := VariableOrbitProgressionScore.visible large mod4 degree hℓ.pos lo vals
  exact ⟨p,hp,by omega,mod,eq,large,lt,VariableOrbitRayScalarTests.tests big nw eq,
    degree,size,axis⟩

theorem infinite : {p : ℕ | Candidate q p}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨p,hp,gt,_,_,a⟩ := unbounded large nw n
  exact ⟨p,⟨hp,a⟩,gt⟩

/-- This is a reduction. The linear certificates at the primes produced
by Dirichlet are still required to deduce any individual exclusion. -/
theorem family (laws : VariableOrbitJacobiInterior.Laws) (n : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), n < p ∧ Automatic p q ∧ (Linear p q → Excluded p q) := by
  obtain ⟨p,hp,gt,_,_,a⟩ := unbounded large nw n
  exact ⟨p,hp,gt,a,VariableOrbitProgressionFamily.integer laws a⟩

#print axioms unbounded
#print axioms infinite
#print axioms family

end
end Proofs.Beal.VariableOrbitProgressionInfinite
