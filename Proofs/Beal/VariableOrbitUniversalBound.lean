module

public import Proofs.Beal.VariableOrbitUniversalFamily
public import Proofs.Beal.VariableOrbitSlopeBound
import Mathlib.Tactic

/-! # Eliminate the slope hypothesis on either side of the conductor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalBound
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitUniversalLocal (Sieve)
open VariableOrbitUniversalFamily (Criterion)
open VariableOrbitUniversalTrace (Pass)
open VariableOrbitCompositeFamily (Tests)
open VariableOrbitSlopeLength (Enough)
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

structure Domain (p q : ℕ) : Prop where
  large : 5≤p
  ne : p≠q
  odd : Odd q
  window : p<q → Enough p (q/p) (q%p)

theorem domain {p q : ℕ} (large : 5≤p) (ne : p≠q) (odd : Odd q)
    (size : q<p ∨ 12*(q/p)+9≤p) : Domain p q := by
  refine ⟨large,ne,odd,fun lt => ?_⟩
  exact VariableOrbitSlopeLength.uniform (size.resolve_left lt.not_gt)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "hv" => IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)

theorem criterion (d : Domain p q) :
    Tests p q ↔ Sieve hv q ∧ Pass p q := by
  rw [VariableOrbitUniversalFamily.criterion]
  constructor
  · exact fun t => ⟨t.exceptional,t.gcd⟩
  rintro ⟨s,test⟩
  have large := d.large
  refine ⟨large,⟨d.ne.symm,by omega⟩,d.odd,fun lt => ?_,s,test⟩
  have po := hp.out.odd_of_ne_two (by omega)
  intro a b c u e
  exact VariableAwaySlope.sound (VariableOrbitSlopeBound.columns po d.odd lt (d.window lt)) d.odd

#print axioms domain
#print axioms criterion

end
end Proofs.Beal.VariableOrbitUniversalBound
