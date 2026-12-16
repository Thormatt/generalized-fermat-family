module

public import Proofs.Beal.VariableOrbitOddMomentSquares
import Mathlib.Tactic

/-! # Elimination of the singular slope with unrestricted residue of p -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentSingular
open VariableOrbitOddMomentLinear VariableOrbitOddMomentPower
open VariableOrbitOddMomentSpecial VariableOrbitOddMomentFloor

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (lt : q<p) (hl : 2<q) (d : ZMod q)

include lt hl

theorem congruent (he : (p:ZMod q) = 1) (h : Test p (line p d)) : d=0 := by
  obtain ⟨H,a,hH,ha,nh,eq,dv,oa⟩ :=
    VariableOrbitOddMomentFactor.adaptive hp.out.one_lt hl he
  have small : 2*H<p := by rw [eq]; nlinarith
  have pos : 0<2*H := by positivity
  have cop := (hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt pos small)).symm
  have e := VariableOrbitOddMomentSquares.total d he eq dv oa
  rw [cut_zero hl (neg lt d) h lt pos cop,mul_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left
    (fun z => nh ((ZMod.natCast_eq_zero_iff _ _).mp z))

theorem singular (h : Test p (line p d)) : d=0 := by
  by_cases he : (p:ZMod q)=1
  · exact congruent lt hl d he h
  · exact one_test lt hl d he h

#print axioms congruent
#print axioms singular

end Proofs.Beal.VariableOrbitOddMomentSingular
