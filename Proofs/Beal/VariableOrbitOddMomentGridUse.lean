module

public import Proofs.Beal.VariableOrbitOddMomentGridSound
public import Proofs.Beal.VariableOrbitOddMomentGridFive
public import Proofs.Beal.VariableOrbitOddMomentGridSeven
public import Proofs.Beal.VariableOrbitOddMomentApply
public import Proofs.Beal.VariableOrbitOddMomentParams
import Mathlib.Tactic

/-! # Every boundary residue excludes the ordinary exceptional digit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentGridUse
open VariableOrbitOddMomentSmooth (Data)
open VariableOrbitOddMomentPower (Test)
open VariableOrbitOddMomentCarry (span row)
open VariableOrbitOddMomentGridSound (witness)
open VariableOrbitOddMomentApply (tower_zero)
set_option maxHeartbeats 900000

variable {p q A H a : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {l d : ZMod q} {up add : Bool}

theorem exclude (qs : q=5 ∨ q=7) (lt : q<p) (data : Data p q A H a up add)
    (nl : l≠0) (ne : l≠1) (nm : l≠ -1) (edge : d=0 ∨ up=true ∧ add=true) :
    ¬ Test p (row (p%span q) l d) := by
  intro test
  have lo : 2≤l.val := by
    have t := ZMod.val_pos.mpr nl
    have r : l.val≠1 := fun e => ne (ZMod.val_injective q (by rw [e,ZMod.val_one]))
    omega
  have hi : l.val<q-1 := by
    have t := l.val_lt
    have z : l.val≠q-1 := by
      intro e
      have w := ZMod.natCast_zmod_val l
      rw [e,Nat.cast_sub hq.out.one_lt.le,Nat.cast_one,ZMod.natCast_self,zero_sub] at w
      exact nm w.symm
    omega
  have ed : d.val=0 ∨ up=true ∧ add=true :=
    edge.imp_left (fun h => by rw [h,ZMod.val_zero])
  have tab : VariableOrbitOddMomentGridTest.test q up add l.val d.val = true := by
    rcases qs with rfl|rfl
    · exact VariableOrbitOddMomentGridFive.checked up add _ _ lo hi d.val_lt ed
    · exact VariableOrbitOddMomentGridSeven.checked up add _ _ lo hi d.val_lt ed
  obtain ⟨bal,tie,r,m,_,dr,pm,hq',hit,box⟩ := witness qs lt data nl ne (d:=d) tab
  have cm : m.Coprime p := (hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt pm (hq'.trans lt))).symm
  have e : p+(if up then 0 else 1)=q*A+(if up then 1 else 0) := by
    have t := data.base
    cases up <;> simpa using t
  have g : p+(if add then 0 else 1)=H/r*(a*r)+(if add then 1 else 0) := by
    rw [←mul_assoc,mul_right_comm,Nat.div_mul_cancel (dr.trans data.dv)]
    have t := data.split
    cases add <;> simpa using t
  exact hit (tower_zero (by omega) lt e g pm cm nl ne test bal tie box)

theorem ordinary (qs : q=5 ∨ q=7) (lt : q<p) (bd : p%q=1 ∨ p%q=q-1)
    (nl : l≠0) (ne : l≠1) (nm : l≠ -1) :
    ¬ Test p (row (p%span q) l d) := by
  intro test
  obtain ⟨_,_,_,_,_,param⟩ := VariableOrbitOddMomentParams.exists_data qs lt bd
  exact exclude qs lt param nl ne nm
    (VariableOrbitOddMomentParams.edge qs lt param nl ne nm test) test

#print axioms exclude
#print axioms ordinary

end Proofs.Beal.VariableOrbitOddMomentGridUse
