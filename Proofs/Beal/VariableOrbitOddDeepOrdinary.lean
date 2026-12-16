module

public import Proofs.Beal.VariableOrbitOddDeepSummation
public import Proofs.Beal.VariableOrbitOddDeepNonzero
public import Proofs.Beal.VariableOrbitOddDeepDivisor
public import Proofs.Beal.VariableOrbitOddMomentFinite
public import Proofs.Beal.VariableOrbitOddMomentNonzero
import Mathlib.Tactic

/-! # From vanishing Jacobi readings to the harmonic obstruction -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepOrdinary
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentCarry
open VariableOrbitOddMomentPower (Test)
open VariableOrbitOddMomentNonzero (Ordinary)
open VariableOrbitOddDeepHarmonic (Harmonic)
open VariableOrbitOddDeepSummation (Equation equation)
open VariableOrbitOddDeepDivisor (Divisors)
open VariableOrbitOddDeepBalanced (prior)
variable {p q A : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {l d : ZMod q}

def allCuts (l c : ZMod q) : Prop :=
  ∀ t : ZMod q, t≠0 → ∃ h : ℕ, 0<h ∧ q-1∣h ∧ (h:ZMod q)=t ∧ Equation l l c h

omit hp hq in
theorem modulus (base : p+1=q*A) (dv : q-1∣A) : span q∣p%span q+1 := by
  have u := (Nat.mod_modEq p (span q)).add_right 1
  exact (u.dvd_iff (dvd_refl _)).mpr (by rw [base]; exact Nat.mul_dvd_mul_left _ dv)

theorem center (lt : q<p) (hl : 3<q) (base : p+1=q*A) (ds : Divisors q A)
    (nl : l≠0) (ne : l≠1) (test : Test p (row (p%span q) l d)) :
    prior (row (p%span q) l d) 0=0 := by
  obtain ⟨h,B,e,dv,avoid⟩ := ds.extra
  exact VariableOrbitOddDeepCut.center lt (by omega) nl ne dv base e avoid test

theorem cuts (lt : q<p) (hl : 3<q) (base : p+1=q*A) (ds : Divisors q A)
    (nl : l≠0) (ne : l≠1) (test : Test p (row (p%span q) l d)) :
    allCuts l (-series (p%span q) l d (q-1)) := by
  intro t nt
  obtain ⟨h,B,e,dv,r,eq⟩ := ds.full t nt
  have nh : (h:ZMod q)≠0 := eq.symm ▸ nt
  have hh := Nat.pos_of_ne_zero (show h≠0 by intro z;rw [z,Nat.cast_zero] at nh;contradiction)
  have power : l^h=1 := by
    obtain ⟨k,hk⟩ := dv
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one nl,one_pow]
  refine ⟨h,hh,dv,eq,equation nl (VariableOrbitOddMomentFinite.scale lt nl ne) ne
    (modulus base ds.dv) hh power ?_⟩
  exact VariableOrbitOddDeepReflect.weighted lt (by omega) nl ne base e dv r nh
    (center lt hl base ds nl ne test) test

theorem ordinary (lt : q<p) (hl : 3<q) (base : p+1=q*A) (ds : Divisors q A)
    (nz : Harmonic q≠0) : Ordinary p q := by
  intro l d nl ne nm test
  exact nz (VariableOrbitOddDeepNonzero.vanish hl nl ne nm (cuts lt hl base ds nl ne test))

#print axioms cuts
#print axioms ordinary

end
end Proofs.Beal.VariableOrbitOddDeepOrdinary
