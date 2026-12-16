module

public import Proofs.Beal.VariableOrbitBernoulliNumerator
public import Proofs.Beal.VariableOrbitResidueTransfer
import Mathlib.Tactic

/-! # One rational numerator on each prescribed progression -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliTransfer
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitHalfAdmissible (P S R Admissible equation)
open VariableOrbitChainAdmissible (M)
open VariableOrbitResidueCount (Good)
open VariableOrbitResidueFermat (allowed lift)
open VariableOrbitResidueCRT (Line build)
open VariableOrbitProgressionSieved (Diagonal)
open VariableOrbitProgressionFamily (Linear)
open VariableOrbitProgressionDeterminant (D)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)

open VariableOrbitBernoulliNumerator (B single)
open VariableOrbitResidueTransfer (Target LinearHit)
open VariableOrbitCompositeFamily (Tests)

variable {q b n : ℕ} [hq : Fact q.Prime] {x d : ZMod q}
    (large : 7≤q) (hx : Good x) (hd : d∈allowed x) (f : Line q b x d)

def Hit (q b n : ℕ) [Fact q.Prime] : Prop :=
  ∃ hp : (P q b n).Prime,
    let _ : Fact (Nat.Prime (P q b n)) := ⟨hp⟩
    Diagonal (P q b n) q ∧ ¬ (q:ℤ) ∣ (B (P q b n) q).num

include large f
theorem hit : Hit q b n ↔ LinearHit q b n := by
  have lt := f.data.start.trans_le (VariableOrbitResidueProgression.start f n)
  apply exists_congr
  intro pr
  let _ : Fact (Nat.Prime (P q b n)) := ⟨pr⟩
  exact and_congr_right' (single (by omega) lt.ne' (hq.out.odd_of_ne_two (by omega)))

include hx hd

section
variable [hp : Fact (Nat.Prime (P q b n))]

theorem criterion : Tests (P q b n) q ↔
    Diagonal (P q b n) q ∧ ¬ (q:ℤ) ∣ (B (P q b n) q).num := by
  have lt := f.data.start.trans_le (VariableOrbitResidueProgression.start f n)
  have o := hq.out.odd_of_ne_two (by omega)
  rw [VariableOrbitResidueProgression.criterion large hx hd f o,
      single (by omega) lt.ne' o]

theorem ordinary (ok : (2:ZMod (q^2))^(q-1)≠1) :
    Tests (P q b n) q ↔ ¬ (q:ℤ) ∣ (B (P q b n) q).num := by
  rw [criterion large hx hd f, and_iff_right (show Diagonal (P q b n) q from
    fun h => (ok h).elim)]

theorem integer (laws : Laws) (di : Diagonal (P q b n) q)
    (ok : ¬ (q:ℤ) ∣ (B (P q b n) q).num) : Excluded (P q b n) q :=
  VariableOrbitCompositeFamily.integer laws ((criterion large hx hd f).mpr ⟨di,ok⟩)
end

theorem transfer (laws : Laws) (many : {n | Hit q b n}.Infinite) : Target q x d :=
  VariableOrbitResidueTransfer.transfer large hx hd (hq.out.odd_of_ne_two (by omega))
    laws f (many.mono fun _ => (hit large f).mp)

omit f in
theorem origins (laws : Laws) :
    {b : ℕ | b.Prime ∧ Admissible q b ∧ Line q b x d ∧
      {p : ℕ | p.Prime ∧ b≤p ∧ b ≡ p [MOD M q]}.Infinite ∧
      ({n | Hit q b n}.Infinite → Target q x d)}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨b,gt,pr,f⟩ := build large hx d N
  exact ⟨b,⟨pr,f.data.allowed,f,VariableOrbitTraceLocal.primes large f.data,
    transfer large hx hd f laws⟩,gt⟩

#print axioms hit
#print axioms criterion
#print axioms ordinary
#print axioms integer
#print axioms transfer
#print axioms origins

end
end Proofs.Beal.VariableOrbitBernoulliTransfer
