module

public import Proofs.Beal.VariableOrbitOddDeepDouble
public import Proofs.Beal.VariableOrbitOddDeepOrdinary
public import Proofs.Beal.VariableOrbitOddDeepExtra
import Mathlib.Tactic

/-! # One further divisor gives the squared-weight identity at one half -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepLast
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddMomentCarry
open VariableOrbitOddMomentPower (Test)
open VariableOrbitOddDeepSummation (Equation equation)
open VariableOrbitOddDeepOrdinary (modulus center)
open VariableOrbitOddDeepDivisor (M build)
variable {p q C : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {l d : ZMod q}

theorem half (lt : q<p) (hl : 3<q) (pos : 0<C) (res : C%(q-1)=1)
    (base : p+1=q*((q-1)*M q*C)) (nl : l≠0) (ne : l≠1) (nm : l≠ -1)
    (test : Test p (row (p%span q) l d)) :
    ∃ h : ℕ, 0<h ∧ q-1∣h ∧ (h:ZMod q)*2=1 ∧
      Equation l (l^2) (-series (p%span q) l d (q-1)) h := by
  obtain ⟨h,B,e,dv,r,eq⟩ := VariableOrbitOddDeepExtra.build hl pos res
  have nh : (h:ZMod q)≠0 := by intro z; rw [z,zero_mul] at eq; exact zero_ne_one eq
  have hh := Nat.pos_of_ne_zero (show h≠0 by intro z;rw [z,Nat.cast_zero] at nh;contradiction)
  have power : (l^2)^h=1 := by
    obtain ⟨k,hk⟩ := dv
    rw [pow_right_comm,hk,pow_mul,ZMod.pow_card_sub_one_eq_one nl,one_pow,one_pow]
  have nz : l^2≠1 := by
    intro t
    exact (sq_eq_one_iff.mp t).elim ne nm
  have ds := build hl pos res
  refine ⟨h,hh,dv,eq,equation nl (VariableOrbitOddMomentFinite.scale lt nl ne) nz
    (modulus base ds.dv) hh power ?_⟩
  exact VariableOrbitOddDeepDouble.weighted lt (by omega) nl ne base e dv r nh
    (center lt hl base ds nl ne test) test

#print axioms half

end
end Proofs.Beal.VariableOrbitOddDeepLast
