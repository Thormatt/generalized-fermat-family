module

public import Proofs.Beal.VariableOrbitResidueFamily
import Mathlib.Tactic

/-! # Two sufficient infinitude inputs for every admissible lift -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitResidueTransfer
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

variable {q b : ℕ} [hq : Fact q.Prime] {x d : ZMod q}
    (large : 7≤q) (hx : Good x) (hd : d∈allowed x) (odd : Odd q) {g : ZMod q}
    (hg : IsPrimitiveRoot g (q-1)) (laws : Laws)

def LinearHit (q b n : ℕ) [Fact q.Prime] : Prop :=
  ∃ hp : (P q b n).Prime,
    let _ : Fact (Nat.Prime (P q b n)) := ⟨hp⟩
    Diagonal (P q b n) q ∧ Linear (P q b n) q

def ShortHit (q b n : ℕ) [Fact q.Prime] (odd : Odd q) (g : ZMod q) : Prop :=
  (S q b n).Prime ∧ (R q b n).Prime ∧ ∃ hp : (P q b n).Prime,
    let _ : Fact (Nat.Prime (P q b n)) := ⟨hp⟩
    Diagonal (P q b n) q ∧ ¬ (q:ℤ) ∣ D (P q b n) odd g

def Target (q : ℕ) [Fact q.Prime] (x d : ZMod q) : Prop :=
  {p : ℕ | p.Prime ∧ (p:ZMod (q^2))=lift x d ∧ Excluded p q}.Infinite

include large hx odd

include hg in
theorem short (f : Line q b x d) {n : ℕ} (ok : ShortHit q b n odd g) :
    LinearHit q b n := by
  obtain ⟨ps,pr,pp,s,z⟩ := ok
  let _ : Fact (Nat.Prime (S q b n)) := ⟨ps⟩
  let _ : Fact (Nat.Prime (R q b n)) := ⟨pr⟩
  let _ : Fact (Nat.Prime (P q b n)) := ⟨pp⟩
  exact ⟨pp,s,(VariableOrbitResidueFamily.linear large hx f odd hg).mpr z⟩

include hd laws

theorem at_index (f : Line q b x d) {n : ℕ} (ok : LinearHit q b n) :
    Nat.Prime (P q b n) ∧ Excluded (P q b n) q := by
  obtain ⟨pp,s,l⟩ := ok
  let _ : Fact (Nat.Prime (P q b n)) := ⟨pp⟩
  exact ⟨pp,VariableOrbitCompositeFamily.integer laws
    ((VariableOrbitResidueProgression.criterion large hx hd f odd).mpr ⟨s,l⟩)⟩

theorem transfer (f : Line q b x d) (many : {n | LinearHit q b n}.Infinite) :
    Target q x d := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨n,ok,gt⟩ := Set.infinite_iff_exists_gt.mp many N
  obtain ⟨pr,e⟩ := at_index large hx hd odd laws f ok
  refine ⟨P q b n,⟨pr,f.data.residue n,e⟩,?_⟩
  rw [equation f.data.mod]
  have m : 0<M q := by unfold M;have := Nat.factorial_pos q;positivity
  exact lt_of_lt_of_le gt ((Nat.le_mul_of_pos_left n m).trans (Nat.le_add_left _ _))

include hg

theorem determinant (f : Line q b x d) (many : {n | ShortHit q b n odd g}.Infinite) :
    Target q x d :=
  transfer large hx hd odd laws f (many.mono (fun _ => short large hx odd hg f))

theorem origins :
    {b : ℕ | b.Prime ∧ Admissible q b ∧ Line q b x d ∧
      {p : ℕ | p.Prime ∧ b≤p ∧ b ≡ p [MOD M q]}.Infinite ∧
      ({n | LinearHit q b n}.Infinite → Target q x d) ∧
      ({n | ShortHit q b n odd g}.Infinite → Target q x d)}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨b,gt,pr,f⟩ := build large hx d N
  exact ⟨b,⟨pr,f.data.allowed,f,VariableOrbitTraceLocal.primes large f.data,
    transfer large hx hd odd laws f,determinant large hx hd odd hg laws f⟩,gt⟩

#print axioms short
#print axioms at_index
#print axioms transfer
#print axioms determinant
#print axioms origins

end
end Proofs.Beal.VariableOrbitResidueTransfer
