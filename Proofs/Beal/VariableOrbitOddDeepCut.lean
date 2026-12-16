module

public import Proofs.Beal.VariableOrbitOddDeepGeometric
import Mathlib.Tactic

/-! # The divisor cut after dropping the zero column -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepCut
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentCarry VariableOrbitOddMomentFloor
open VariableOrbitOddMomentVariable (rectangle from_zero)
open VariableOrbitOddMomentPeriod (anti_row)
open VariableOrbitOddMomentPower (Test)
open VariableOrbitOddDeepBalanced (prior)
variable {p q A h B : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {l d : ZMod q}

def short (F : ℕ → ZMod q) (h B b : ℕ) :=
  ∑ t ∈ range (B*(q*b%h)), F (q*t+q*b/h)

theorem cut (lt : q<p) (hl : 2<q) (nl : l≠0) (ne : l≠1)
    (dv : q-1∣A) (base : p+1=q*A) (split : A=h*B)
    (test : Test p (row (p%span q) l d)) :
    ((h:ZMod q)-1)*prior (row (p%span q) l d) 0 +
    ∑ b ∈ Ico 1 h, short (row (p%span q) l d) h B b = 0 := by
  have ha : 0<A := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at base; omega)
  have hh : 0<h := Nat.pos_of_ne_zero (fun z => by rw [z,zero_mul] at split; omega)
  have ca : A.Coprime p := by
    have h : (q*A).Coprime p := by rw [←base]; simp
    exact Nat.Coprime.of_dvd_left (dvd_mul_left _ _) h
  have ch : h.Coprime p := Nat.Coprime.of_dvd_left ⟨B,split⟩ ca
  let F := row (p%span q) l d
  have big := cut_zero hl (anti_row nl d p) test lt (Nat.mul_pos hh ha) (ch.mul_left ca)
  have small := cut_zero hl (anti_row nl d p) test lt ha ca
  rw [from_zero,rectangle,sum_comm,←sum_range_add_sum_Ico _ (show 1≤h by omega),
    sum_range_one] at big
  rw [from_zero] at small
  have z : ∑ t ∈ range A, pre F (p*(h*t+0)/(h*A))=0 := by
    refine Eq.trans ?_ small
    apply sum_congr rfl
    intro t _
    rw [add_zero,mul_left_comm p,Nat.mul_div_mul_left _ _ hh]
  change ∑ t ∈ range A, pre F (p*(h*t+0)/(h*A)) +
    ∑ b ∈ Ico 1 h, ∑ t ∈ range A, pre F (p*(h*t+b)/(h*A)) = 0 at big
  rw [z,zero_add] at big
  have step (b : ℕ) (hb : b∈Ico 1 h) :
      ∑ t ∈ range A, pre F (p*(h*t+b)/(h*A)) = prior F 0 + short F h B b :=
    VariableOrbitOddDeepColumn.compute lt hl nl ne dv base split
      (mem_Ico.mp hb).2 (mem_Ico.mp hb).1 test
  rw [sum_congr rfl step,sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,
    Nat.cast_sub hh,Nat.cast_one] at big
  exact big

theorem center (lt : q<p) (hl : 2<q) (nl : l≠0) (ne : l≠1)
    (dv : q-1∣B) (base : p+1=q*A) (split : A=h*B) (avoid : (h:ZMod q)≠1)
    (test : Test p (row (p%span q) l d)) :
    prior (row (p%span q) l d) 0=0 := by
  have da : q-1∣A := split.symm ▸ dvd_mul_of_dvd_right dv _
  have z := cut lt hl nl ne da base split test
  have zero (b : ℕ) (_ : b∈Ico 1 h) :
      short (row (p%span q) l d) h B b = 0 :=
    VariableOrbitOddDeepBalanced.zero nl ne (dvd_mul_of_dvd_left dv _) _ _ _
  rw [sum_eq_zero zero,add_zero] at z
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr avoid)

#print axioms cut
#print axioms center

end
end Proofs.Beal.VariableOrbitOddDeepCut
