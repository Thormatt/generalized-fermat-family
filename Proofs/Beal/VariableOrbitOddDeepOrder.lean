module

public import Proofs.Beal.VariableOrbitOddDeepLines
public import Proofs.Beal.VariableOrbitOddDeepPlacement
import Mathlib.Tactic

/-! # Infinitely many prime orders and all three exponent placements on the selected progression -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddDeepProgression (On Offsets)
open VariableOrbitOddDeepLines (passing)
open VariableOrbitOddDeepAudit (Pass Candidates)
open VariableOrbitOddDeepPlacement (Placements multiples)
open VariableOrbitOddStrongPrime (Special)
open VariableOrbitOddStrongInfinite (Exact)
open VariableOrbitRayShiftScalar (fermat)
variable {p q c : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def Orders (q c : ℕ) : Prop :=
  ∀ {a b : ℤ}, IsCoprime a b → ¬Special q a b →
    Set.Infinite {r : ℕ | ∃ p ∈ Candidates q c, Exact p q r a b}

def Every (q c : ℕ) [Fact q.Prime] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], On q c p →
    p∈Candidates q c ∧ Pass p q ∧ Placements p q

theorem every (hl : 3<q) (nw : (fermat 2 q:ZMod q)≠0) (off : Offsets q c) :
    Every q c := by
  intro p pr e
  obtain ⟨size,lt⟩ := VariableOrbitOddDeepSize.automatic hl off e
  have good := passing hl nw off e
  exact ⟨⟨lt,size,pr.out,e⟩,good,multiples good.2.2.2.2.1 (pr.out.odd_of_ne_two (by omega))⟩

theorem orders (many : (Candidates q c).Infinite) (all : Every q c) : Orders q c := by
  intro a b cop off
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p,mem,lt⟩ := Set.infinite_iff_exists_gt.mp many N
  let _ : Fact p.Prime := ⟨mem.2.2.1⟩
  obtain ⟨r,hr⟩ := (all p mem.2.2.2).2.1.2.2.2.1.2.2 cop off
  exact ⟨r,⟨p,mem,hr⟩,lt.trans hr.1⟩

#print axioms every
#print axioms orders

end
end Proofs.Beal.VariableOrbitOddDeepOrder
