module

public import Proofs.Beal.VariableOrbitReverseEndpoints
public import Proofs.Beal.VariableOrbitReverseTail
public import Proofs.Beal.VariableOrbitFilteredSieve
import Mathlib.Tactic

/-! # The exact remaining tests after the initial Bernoulli degrees -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseReduction
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitReverseRange (Initial)
open VariableOrbitReverseTail (depth)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitProgressionConvolution (M)
open VariableOrbitUniversalAlgebra (P)
open VariableOrbitProgressionFamily (Linear)
open VariableOrbitJacobiInfinite (Pass)
open VariableOrbitFilteredSieve (Exceptional)
open VariableOrbitCompositeFamily (Tests)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)
variable {p q k : ℕ} [Fact p.Prime] [hq : Fact q.Prime]

def Late (p q k : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  row p q (q-1) ∣ P p q ∧ ∀ n : ℕ, k<n → n<q → Odd n → row p q n ∣ M p q

def Shift (p q : ℕ) [Fact q.Prime] : Prop :=
  IsCoprime (VariableOrbitUniversalShift.S p q) (cyclotomic p (ZMod q))

def Rest (p q k : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  VariableAwaySlope.Sound p q ∧ Exceptional p q ∧ Late p q k

theorem linear (large : 2<p) (lt : p<q) (ok : Initial p q k) :
    Linear p q ↔ Late p q k := by
  have odd := hq.out.odd_of_ne_two (large.trans lt).ne'
  have ne : (p:ZMod q)≠1 := by
    intro e
    have := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt lt,ZMod.val_one] at this
    omega
  rw [VariableOrbitBernoulliLinear.criterion lt.ne large odd,
    VariableOrbitBernoulliLinear.Degrees,and_iff_right ne,Late]
  refine and_congr_right fun _ => ⟨fun f n lo hi o => f n (by omega) hi o,?_⟩
  intro f n _ hi o
  rcases le_or_gt n k with l|l
  · exact ok n l o
  exact f n l hi o

theorem exact_test (large : 5≤p) (endpoints : Pass p q) (ok : Initial p q k) :
    Tests p q ↔ Rest p q k ∧ Shift p q := by
  obtain ⟨_,lt,odd,_,⟨W,test⟩,axis,_⟩ := endpoints
  have h : VariableAwayFields.Range p q := ⟨lt.ne',by omega⟩
  have ax := (VariableOrbitJacobiAxisTest.criterion lt.ne odd rfl test).mp axis
  have lin := linear (by omega : 2<p) lt ok
  have vis := VariableOrbitUniversalCyclotomic.criterion h odd
  rw [VariableOrbitUniversalFamily.criterion]
  constructor
  · intro t
    obtain ⟨⟨l,v⟩,_⟩ := (VariableOrbitUniversalTrace.exact_test h odd).mp t.gcd
    exact ⟨⟨t.slope lt,t.exceptional,lin.mp l⟩,vis.mpr v⟩
  rintro ⟨⟨s,e,l⟩,v⟩
  exact ⟨large,h,odd,fun _ => s,e,
    (VariableOrbitUniversalTrace.exact_test h odd).mpr ⟨⟨lin.mpr l,vis.mp v⟩,ax⟩⟩

theorem integer (large : 5≤p) (laws : Laws) (endpoints : Pass p q) (ok : Initial p q k)
    (tail : Rest p q k) (shift : Shift p q) : Excluded p q := by
  intro x y z nz gcd
  exact VariableOrbitCompositeFamily.integer laws
    ((exact_test large endpoints ok).mpr ⟨tail,shift⟩) nz gcd

#print axioms linear
#print axioms exact_test
#print axioms integer

end
end Proofs.Beal.VariableOrbitReverseReduction
