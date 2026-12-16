module

public import Proofs.Beal.VariableOrbitSweepWide
public import Proofs.Beal.VariableOrbitSweepDual
public import Proofs.Beal.VariableOrbitSweepMixed
public import Proofs.Beal.VariableOrbitSweepSlope
public import Proofs.Beal.VariableOrbitSweepVisibility
public import Proofs.Beal.VariableOrbitRayShiftLarge
import Mathlib.Tactic

/-! # Verify a packed certificate outside the local sieve -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepPacked
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitCompositeFamily (Tests)
open VariableOrbitSweepWide (order)
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

structure Cert where
  d : ℕ
  y : ℕ
  weights : ℕ
  dual : VariableOrbitSweepDual.Cert
  g : ℕ
  rows : List ℕ
  visibility : VariableOrbitSweepVisibility.Cert

def check (p q : ℕ) (c : Cert) : Bool :=
  VariableOrbitSweepWide.check p q c.d c.y c.weights &&
  VariableOrbitSweepDual.check p q c.dual &&
  VariableOrbitSweepMixed.check p q c.g c.rows &&
  (decide (q<p) || VariableOrbitSweepSlope.check p q) &&
  (decide (q≤c.d) || decide (7≤p ∧ 2*c.d=p-1) ||
    VariableOrbitSweepVisibility.check p q c.visibility)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "hv" => IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)

theorem verify (large : 5≤p) (ne : p≠q) (odd : Odd q)
    (sieve : VariableDiagonalSieve.Tests hv q) (c : Cert) (ok : check p q c) :
    Tests p q := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨wide,real⟩,mix⟩,slope⟩,vis⟩ := ok
  have po := hp.out.odd_of_ne_two (by omega)
  have h : VariableAwayFields.Range p q := ⟨ne.symm,by omega⟩
  have parts := wide
  rw [VariableOrbitSweepWide.check,Bool.and_eq_true,Bool.and_eq_true] at parts
  have e : orderOf (q:ZMod p)=c.d := order parts.1.1
  obtain ⟨D,A,b,t⟩ := VariableOrbitSweepDual.sound (p:=p) (q:=q) c.dual real
  have mixed := VariableOrbitSweepMixed.verify ne po odd c.g c.rows mix
  refine VariableOrbitSweepWide.tests ⟨large,h,odd,?_,sieve,⟨D,A,b,t⟩,?_,mixed⟩
    c.d c.y c.weights wide
  · intro lt
    exact VariableOrbitSweepSlope.sound ne.symm po odd (slope.resolve_left lt.not_gt)
  intro br w hw
  have a := parts.1.2
  have degree : Odd (orderOf (q:ZMod p)) := by
    rw [e]
    exact Nat.not_even_iff_odd.mp fun ev =>
      VariableOrbitSweepWide.axis a (VariableOrbitJacobiAxisFold.even ev _)
  rcases vis with (lt|full)|v
  · exact VariableOrbitRayShiftLarge.visible h br odd hw degree (by rw [e];exact lt)
  · exact VariableOrbitRayShiftDual.of_degree h br odd hw full.1 degree (by rw [e];exact full.2) t
  exact VariableOrbitSweepVisibility.all h odd hw c.visibility v br

#print axioms verify

end
end Proofs.Beal.VariableOrbitSweepPacked
