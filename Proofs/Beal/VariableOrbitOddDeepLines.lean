module

public import Proofs.Beal.VariableOrbitOddDeepUpgrade
public import Proofs.Beal.VariableOrbitOddDeepAudit
public import Proofs.Beal.VariableOrbitOddDeepSize
import Mathlib.Tactic

/-! # The first congruence with either of two independent obstructions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepLines
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddDeepDivisor (M build)
open VariableOrbitOddDeepProgression (On Offsets factor)
open VariableOrbitOddDeepHarmonic (Harmonic)
open VariableOrbitOddDeepAudit (Pass pass Passing Candidates)
open VariableOrbitOddReady (Cross)
open VariableOrbitOddMomentNonzero (Ordinary)
open VariableOrbitOddStrongPrime (Special witness_of_bad special_of_cross)
open VariableOrbitOddStrongInfinite (upgrade)
open VariableOrbitOddDeepUniform (Factors effects test)
open VariableOrbitRayShiftScalar (fermat)
variable {p q c C : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def Clear (q : ℕ) [Fact q.Prime] : Prop :=
  (fermat 2 q:ZMod q)≠0 ∨ Harmonic q≠0

theorem full (hl : 3<q) (pos : 0<C) (res : C%(q-1)=1)
    (eq : p+1=q*((q-1)*M q*C)) (cl : Clear q) : Ordinary p q := by
  have lt := (VariableOrbitOddDeepSize.size hl pos eq).2
  rcases cl with nw|nh
  · exact VariableOrbitOddDeepUpgrade.ordinary lt hl pos res eq nw
  exact VariableOrbitOddDeepOrdinary.ordinary lt hl eq (build hl pos res) nh

theorem basic (hl : 3<q) (pos : 0<C) (res : C%(q-1)=1)
    (eq : p+1=q*((q-1)*M q*C)) (cl : Clear q) : Cross p q ∧ Factors p q := by
  have lt := (VariableOrbitOddDeepSize.size hl pos eq).2
  have h : 2<q := by omega
  have t := test lt h (full hl pos res eq cl)
  refine ⟨fun {_ _ _} => VariableOrbitOddCharacter.cross lt h t,?_⟩
  intro a b cop off
  have sum := VariableOrbitOddStrongExamples.nonzero (hp.out.odd_of_ne_two (by omega)) off
  apply upgrade (h.trans lt) cop
  apply witness_of_bad sum
  exact fun good => off (special_of_cross h cop
    (VariableOrbitOddStrongCross.cross lt h t cop sum good))

theorem passing (hl : 3<q) (nw : (fermat 2 q:ZMod q)≠0) (off : Offsets q c)
    (e : On q c p) : Pass p q := by
  obtain ⟨size,lt⟩ := VariableOrbitOddDeepSize.automatic hl off e
  have s := (off.2.2.2 p hp.out lt e).1
  exact pass lt hl off e size (effects lt (by omega) s
    (VariableOrbitOddDeepUpgrade.all lt hl off e nw))

theorem exact_set (hl : 3<q) (nw : (fermat 2 q:ZMod q)≠0) (off : Offsets q c) :
    Passing q c = Candidates q c := by
  ext p
  constructor
  · exact fun h => h.1
  intro h
  let _ : Fact p.Prime := ⟨h.2.2.1⟩
  exact ⟨h,h.2.2.1,passing hl nw off h.2.2.2⟩

#print axioms basic
#print axioms passing
#print axioms exact_set

end
end Proofs.Beal.VariableOrbitOddDeepLines
