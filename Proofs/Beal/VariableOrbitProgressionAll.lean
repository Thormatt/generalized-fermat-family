module

public import Proofs.Beal.VariableOrbitProgressionChoice
public import Proofs.Beal.VariableOrbitProgressionSieved
import Mathlib.Tactic

/-! # Infinitely many candidates at every right prime with only the diagonal exception -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionAll
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProgressionSieved (LocalData Diagonal)
open VariableOrbitProgressionCriterion (Pass)
open VariableOrbitProgressionExceptions (reduction)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "F" => (2:ZMod (q^2))^(q-1)

structure Candidate (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop where
  data : LocalData p q
  ax : (p:ZMod (q^2))≠ -1
  ram : (p:ZMod (q^2))≠ -(((2:ZMod (q^2))^(q-1))^2)

theorem unbounded (large : 5≤q) (n : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), n < p ∧ p%8=7 ∧ Candidate p q := by
  have big : 2<q := by omega
  obtain ⟨x,red,ax,ram⟩ := VariableOrbitProgressionChoice.pick big
  obtain ⟨ℓ,hℓ,lo,hi⟩ := VariableOrbitProgressionBertrand.pick large
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨p,hp,gt,lt,mod,eq,vals⟩ := VariableOrbitPrimeProgression.prime large lo hi
    (VariableOrbitProgressionExceptions.unit red) (max n (q^(q-2)))
  have mod4 : p%4=3 := by omega
  have cls : (p:ZMod q)= -1 := by rw [←map_natCast (reduction q),eq,red]
  have degree := VariableOrbitProgressionOrder.odd big lt mod4 cls
  have odd := hq.out.odd_of_ne_two big.ne'
  have size := VariableOrbitRayShiftLarge.enough odd degree (by omega)
  have axis := VariableOrbitProgressionScore.visible large mod4 degree hℓ.pos lo vals
  exact ⟨p,hp,by omega,mod,⟨large,lt,cls,degree,size,axis⟩,by rw [eq];exact ax,
    by rw [eq];exact ram⟩

theorem infinite (large : 5≤q) : {p : ℕ | ∃ _ : Fact p.Prime, Candidate p q}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨p,hp,gt,_,a⟩ := unbounded large n
  exact ⟨p,⟨hp,a⟩,gt⟩

theorem integer (laws : Laws) (a : Candidate p q) (d : Diagonal p q) (ok : Pass p q) :
    Excluded p q :=
  VariableOrbitProgressionSieved.away laws a.data a.ax a.ram d ok

theorem regular_two (laws : Laws) (nw : F≠1) (a : Candidate p q) (ok : Pass p q) :
    Excluded p q :=
  integer laws a (fun e => (nw e).elim) ok

/-- The antecedent for Diagonal is base-two Wieferich at q. -/
theorem family (laws : Laws) (large : 5≤q) (n : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), n < p ∧ Candidate p q ∧
      (Diagonal p q → Pass p q → Excluded p q) := by
  obtain ⟨p,hp,gt,_,a⟩ := unbounded large n
  exact ⟨p,hp,gt,a,integer laws a⟩

#print axioms unbounded
#print axioms infinite
#print axioms integer
#print axioms regular_two
#print axioms family

end
end Proofs.Beal.VariableOrbitProgressionAll
