module

public import Proofs.Beal.VariableOrbitTraceCRT
public import Proofs.Beal.VariableOrbitTraceSubset
public import Proofs.Beal.VariableOrbitHalfProgression
import Mathlib.Tactic

/-! # Every nonzero subset sum gives admissible prime chains with fixed trace -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTraceFamily
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitHalfAdmissible (P Admissible residues equation)
open VariableOrbitChainAdmissible (M small)
open VariableOrbitTracePattern (Pattern band target)
open VariableOrbitTracePacking (good)
open VariableOrbitTraceSubset (weight)
open VariableOrbitHalfProgression (Family)
open VariableOrbitProgressionExceptions (reduction)

variable {q b : ℕ} [hq : Fact q.Prime] {u : Finset ℕ}
local notation "Q" => ZMod (q^2)

omit hq in
theorem propagate (large : 7≤q) (s : Pattern q b u) (n : ℕ) :
    Pattern q (P q b n) u := by
  have e := equation s.1 q n
  refine ⟨?_,?_,?_⟩
  · have v := s.1
    rw [e,M,show 16*q^2*q.factorial*n=16*(q^2*q.factorial*n) by ring]
    omega
  · have d : q-1 ∣ M q := dvd_mul_of_dvd_right
      (Nat.dvd_factorial (by omega) (Nat.sub_le _ _)) _
    rw [e,add_right_comm]
    exact dvd_add s.2.1 (dvd_mul_of_dvd_left d _)
  intro i pr lt
  rw [residues s.1 q n (small i pr lt.le),s.2.2 i pr lt]

theorem admissible (large : 7≤q) (sub : u⊆band q) (red : (b:ZMod q)= -1)
    (h : Pattern q b u) : Admissible q b := by
  apply VariableOrbitHalfAdmissible.admissible large h.1
  intro l pr big le
  let _ : Fact l.Prime := ⟨pr⟩
  rcases le.eq_or_lt with rfl|lt
  · rw [red,neg_neg]
    exact VariableOrbitChainSign.one (by omega)
  rw [h.2.2 l pr lt]
  by_cases sel : l ∈ u
  · exact (VariableOrbitTracePattern.selected large sub sel).1
  rw [target,ite_eq_right sel]
  by_cases e : l=3
  · subst l
    refine ⟨one_ne_zero,?_,?_⟩
    · intro a
      have z : (2:ZMod 3)=0 := by linear_combination a
      rw [←Nat.cast_two,ZMod.natCast_eq_zero_iff] at z
      omega
    rw [show (3:ZMod 3)=0 from by exact_mod_cast ZMod.natCast_self 3,neg_zero]
    exact one_ne_zero
  exact VariableOrbitChainSign.one (by omega)

theorem realize (large : 7≤q) {x : Q} (red : reduction q x= -1)
    (ok : u ∈ good (band q) (weight q) 0) :
    {b : ℕ | b.Prime ∧ Pattern q b u ∧ Family q b x}.Infinite := by
  have sub : u⊆band q := mem_powerset.mp (mem_filter.mp ok).1
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨b,gt,hb,x0,h⟩ := VariableOrbitTraceCRT.prescribe large sub
    (VariableOrbitProgressionExceptions.unit red) (max N q)
  have mod := h.1
  have cls : (b:ZMod q)= -1 := by rw [←map_natCast (reduction q),x0,red]
  have prop := propagate large h
  refine ⟨b,⟨hb,h,by omega,mod,fun n => ⟨(prop n).1,(prop n).2.1⟩,
    admissible large sub cls h,?_,?_⟩,by omega⟩
  · intro n
    rw [residues mod q n (show q^2 ∣ M q from
      dvd_mul_of_dvd_left (dvd_mul_left _ 16) _),x0]
  intro n _
  exact (VariableOrbitTraceSubset.valid large sub (prop n)).mpr ok

#print axioms propagate
#print axioms admissible
#print axioms realize

end
end Proofs.Beal.VariableOrbitTraceFamily
