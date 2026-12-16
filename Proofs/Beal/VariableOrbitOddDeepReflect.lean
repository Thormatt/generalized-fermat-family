module

public import Proofs.Beal.VariableOrbitOddDeepCut
import Mathlib.Tactic

/-! # Pair the opposite offsets in every divisor cut -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepReflect
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentCarry VariableOrbitOddDeepGeometric
open VariableOrbitOddDeepCut (cut short)
open VariableOrbitOddDeepBalanced (prior)
open VariableOrbitOddMomentPower (Test)
variable {p q A h B : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {l d : ZMod q}

theorem flip (nh : (h:ZMod q)≠0) {b : ℕ} (hb : b∈Ico 1 h) :
    q*b/h < q ∧ q*(h-b)/h = q-1-q*b/h := by
  obtain ⟨pos,lt⟩ := mem_Ico.mp hb
  have hh : 0<h := by omega
  have hi : q*b/h<q := (Nat.div_lt_iff_lt_mul hh).mpr (Nat.mul_lt_mul_of_pos_left lt hq.out.pos)
  have cp : q.Coprime h := hq.out.coprime_iff_not_dvd.mpr
    ((ZMod.natCast_eq_zero_iff _ _).not.mp nh)
  have nn : ¬h∣q*b := fun hv => (Nat.not_dvd_of_pos_of_lt pos lt)
    (cp.symm.dvd_of_dvd_mul_left hv)
  have lo : q*b/h*h < q*b := by
    refine lt_of_le_of_ne (Nat.div_mul_le_self _ _) ?_
    exact fun he => nn ⟨q*b/h,by rw [Nat.mul_comm h,he]⟩
  have top := Nat.lt_mul_div_succ (q*b) hh
  have rem : q*(h-b)+q*b=q*h := by rw [←Nat.mul_add,Nat.sub_add_cancel lt.le]
  have eq : (q-1-q*b/h)+(q*b/h+1)=q := by omega
  refine ⟨hi,Nat.div_eq_of_lt_le ?_ ?_⟩ <;> nlinarith [congrArg (· * h) eq]

theorem weighted (lt : q<p) (hl : 2<q) (nl : l≠0) (ne : l≠1)
    (base : p+1=q*A) (split : A=h*B) (dv : q-1∣h) (r : B%(q-1)=1)
    (nh : (h:ZMod q)≠0) (zero : prior (row (p%span q) l d) 0=0)
    (test : Test p (row (p%span q) l d)) :
    ∑ b ∈ range h, (1-l^b)*series (p%span q) l d (q*b/h) = 0 := by
  have da : q-1∣A := by rw [split]; exact dvd_mul_of_dvd_left dv _
  have bd : span q ∣ p%span q+1 := by
    have u := (Nat.mod_modEq p (span q)).add_right 1
    exact (u.dvd_iff (dvd_refl _)).mpr (by rw [base]; exact Nat.mul_dvd_mul_left _ da)
  have c := cut lt hl nl ne da base split test
  rw [zero,mul_zero,zero_add] at c
  let f := fun b => weight l b * series (p%span q) l d (q*b/h)
  have part (b : ℕ) (hb : b∈Ico 1 h) :
      short (row (p%span q) l d) h B b = f b + f (h-b) := by
    obtain ⟨hu,eq⟩ := flip nh hb
    unfold short f
    rw [forward nl ne bd d dv r (mem_Ico.mp hb).2 hu,eq]
  rw [sum_congr rfl part,sum_add_distrib,←VariableOrbitOddMomentFold.reflect f h,←two_mul] at c
  have two : (2:ZMod q)≠0 := by
    rw [←Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hl
  have z := (mul_eq_zero.mp c).resolve_left two
  have hh : 1≤h := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.cast_zero] at nh; contradiction)
  rw [←sum_range_add_sum_Ico _ hh,sum_range_one,pow_zero,sub_self,zero_mul,zero_add]
  simp only [f,weight,div_mul_eq_mul_div,←Finset.sum_div] at z
  exact (div_eq_zero_iff.mp z).resolve_right (sub_ne_zero.mpr (Ne.symm ne))

#print axioms weighted

end
end Proofs.Beal.VariableOrbitOddDeepReflect
