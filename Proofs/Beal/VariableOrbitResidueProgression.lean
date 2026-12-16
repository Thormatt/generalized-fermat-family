module

public import Proofs.Beal.VariableOrbitResidueOrder
public import Proofs.Beal.VariableOrbitResidueCRT
public import Proofs.Beal.VariableOrbitTraceLocal
public import Proofs.Beal.VariableOrbitGeneralFamily
import Mathlib.Tactic

/-! # Only the linear test and possible base-two sieve remain on every line -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitResidueProgression
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitResidueCount (Good)
open VariableOrbitHalfAdmissible (P R S equation)
open VariableOrbitResidueCRT (Line)
open VariableOrbitResidueFermat (allowed lift reduce)
open VariableOrbitProgressionSieved (Diagonal)
open VariableOrbitProgressionFamily (Linear)
open VariableOrbitUniversalTrace (Pass)
open VariableOrbitCompositeFamily (Tests)
open VariableOrbitUniversalLocal (Sieve)
open VariableOrbitSlopeQuotient (π)
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ
variable {q b n : ℕ} [hq : Fact q.Prime] {x d : ZMod q}
    (large : 7≤q) (hx : Good x) (hd : d∈allowed x) (f : Line q b x d)
local notation "hv" => IsCyclotomicExtension.zeta_spec (P q b n) ℚ (CyclotomicField (P q b n) ℚ)

include f

theorem start (n : ℕ) : b≤P q b n := by
  rw [equation f.data.mod]
  exact Nat.le_add_right _ _

theorem signs (n : ℕ) (ok : Good x) : Good (-(P q b n:ZMod q)) := by
  rwa [←map_natCast (π q),f.data.residue,reduce,neg_neg]

variable [hp : Fact (Nat.Prime (P q b n))] (odd : Odd q)
include large hx odd

theorem pass : Pass (P q b n) q ↔ Linear (P q b n) q := by
  have lt : q<(P q b n) := (lt_of_lt_of_le f.data.start (start f n))
  have high : 2<(P q b n) := by omega
  have h : VariableAwayFields.Range (P q b n) q := ⟨lt.ne,high⟩
  have mod := (f.data.side n).1
  have ro : Odd ((P q b n)/2) := ⟨(P q b n)/4,by omega⟩
  have od := (VariableOrbitGeneralTrace.symbol
    (show (P q b n)=2*((P q b n)/2)+1 by omega) ro lt odd).mpr
    (VariableOrbitResidueOrder.plus (signs f n hx))
  have bound := VariableOrbitRayShiftLarge.enough odd od (f.big.trans (start f n))
  have axis := VariableOrbitTraceLocal.nonzero large (by omega : (P q b n)%4=3) od (f.data.trace n)
  rw [VariableOrbitUniversalLocal.reduced h odd]
  exact ⟨fun t => t.1,fun l => ⟨l,axis,fun bad => (bad.not_ge bound).elim⟩⟩

include hd

omit large in
theorem sieve : Sieve hv q ↔ Diagonal (P q b n) q := by
  obtain ⟨ax,ram⟩ := VariableOrbitResidueFermat.lines hx hd (f.data.residue n)
  have eq : (2:ZMod (q^2))^(q-1)=1 ↔
      (VariableOrbitRayShiftScalar.fermat 2 q:ZMod q)=0 := by
    rw [←show ((2:ℕ):ZMod (q^2))=2 from Nat.cast_two,VariableOrbitUniversalScalar.expansion
      (Nat.coprime_two_left.mpr odd) (by decide),VariableOrbitUniversalScalar.vanish]
  rw [Diagonal,eq]
  exact ⟨fun t => t.equal,fun t => ⟨t,fun e => (ax e).elim,fun e => (ram e).elim⟩⟩

theorem criterion : Tests (P q b n) q ↔ Diagonal (P q b n) q ∧ Linear (P q b n) q := by
  have lt := lt_of_lt_of_le f.data.start (start f n)
  have high : 5≤(P q b n) := by omega
  have dom := VariableOrbitUniversalBound.domain high lt.ne' odd (Or.inl lt)
  rw [VariableOrbitUniversalBound.criterion dom,sieve hx hd f odd,pass large hx f odd]

#print axioms pass
#print axioms sieve
#print axioms criterion

end
end Proofs.Beal.VariableOrbitResidueProgression
