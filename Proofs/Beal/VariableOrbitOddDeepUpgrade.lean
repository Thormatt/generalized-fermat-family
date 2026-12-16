module

public import Proofs.Beal.VariableOrbitOddDeepParityEnd
public import Proofs.Beal.VariableOrbitOddDeepTwo
public import Proofs.Beal.VariableOrbitOddDeepLast
public import Proofs.Beal.VariableOrbitOddDeepProgression
import Mathlib.Tactic

/-! # No separate harmonic test for the initial congruence -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepUpgrade
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddMomentNonzero (Ordinary)
open VariableOrbitOddDeepDivisor (M build)
open VariableOrbitOddDeepOrdinary (cuts)
open VariableOrbitOddDeepLast (half)
open VariableOrbitOddDeepProgression (On Offsets)
open VariableOrbitRayShiftScalar (fermat)
variable {p q C c : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem ordinary (lt : q<p) (hl : 3<q) (pos : 0<C) (res : C%(q-1)=1)
    (base : p+1=q*((q-1)*M q*C)) (nw : (fermat 2 q:ZMod q)≠0) : Ordinary p q := by
  intro l d nl ne nm test
  have main := cuts lt hl base (build hl pos res) nl ne test
  have extra := half lt hl pos res base nl ne nm test
  exact nw (VariableOrbitOddDeepTwo.vanish hl
    (VariableOrbitOddDeepParityEnd.vanish hl nl ne nm main extra))

theorem all (lt : q<p) (hl : 3<q) (off : Offsets q c) (e : On q c p)
    (nw : (fermat 2 q:ZMod q)≠0) : Ordinary p q := by
  obtain ⟨C,pos,res,base⟩ := VariableOrbitOddDeepProgression.factor hl off.1 off.2.1 e
  exact ordinary lt hl pos res base nw

#print axioms ordinary
#print axioms all

end
end Proofs.Beal.VariableOrbitOddDeepUpgrade
