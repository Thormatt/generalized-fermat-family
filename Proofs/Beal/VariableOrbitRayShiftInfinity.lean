module

public import Proofs.Beal.VariableOrbitRayShiftSmall
import Mathlib.Tactic

/-! # Infinity shifts below the conductor

After clearing denominators the two binomial sums have odd support
below 2q. A Fourier coefficient disjoint from the constant correction
forces visibility, with only the pair (5,3) left for direct calculation.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftInfinity
open Finset VariableWitt VariableCharacter VariableCusp VariableSplitWitt
open VariableOrbitRayShiftDigit VariableOrbitRayShiftDouble
open VariableOrbitRayShiftOrbit VariableOrbitRayShiftFourier
open VariableOrbitRayShiftBinomial VariableOrbitRayShiftSmall
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {K : Type*} [Field K]

def F (q : ℕ) (a x : K) :=
  -P q x*(1-x^q) + P q (-x)*(1+x^q) + a*(1-x^(2*q))

theorem expand (q : ℕ) (a x : K) : F q a x =
    value (Ico 1 q) (fun i => (entry q i:K)*((-1:K)^i-1)) id x +
    value (Ico 1 q) (fun i => (entry q i:K)*((-1:K)^i+1)) (fun i => i+q) x +
    (a*x^0-a*x^(2*q)) := by
  rw [F,value,value,pow_zero,←mul_sub,←sum_add_distrib,neg_mul,
    neg_add_eq_sub]
  simp only [P,sum_mul,←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [id_eq,show -x= -1*x by ring,mul_pow,pow_add]
  ring

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    [CharP K q] [Finite K] {w : K}
    (h : VariableAwayFields.Range p q) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (br : Branch)

def correction (p q : ℕ) [Fact q.Prime] [CharP K q] (br : Branch) : K :=
  (VariableOrbitRayShiftDouble.constant p q br:K)*D (p:W q K)

theorem clear (off : br≠.axis) :
    shift q (ρ q K (disk h br odd hw).E)*((1+w^q)*(1-w^q)) =
      F q (correction p q br) w := by
  have a := plus_unit h hw
  have b := minus_unit (q:=q) hw
  rw [map_add,map_one,residue_liftRoot] at a
  rw [map_sub,map_one,residue_liftRoot] at b
  have pa : (1+w^q)≠0 := by
    rw [←one_pow q,←add_pow_char]; exact pow_ne_zero q a
  have pb : (1-w^q)≠0 := by
    rw [←one_pow q,←sub_pow_char]; exact pow_ne_zero q b
  rw [infinity h odd hw br off,
    show d q (w^2)-2*d q w=d q (w^2)-d q w-d q w by ring,
    ←plus h hw,d_eq,positive,negative odd,add_pow_char,sub_pow_char,
    one_pow,F,correction,show w^(2*q)=(w^q)^2 by rw [←pow_mul,mul_comm 2]]
  field_simp
  ring

theorem test (off : br≠.axis) :
    ¬Shift h br odd hw ↔ F q (correction p q br) w=0 := by
  have a := plus_unit h hw
  have b := minus_unit (q:=q) hw
  rw [map_add,map_one,residue_liftRoot] at a
  rw [map_sub,map_one,residue_liftRoot] at b
  have pa : (1+w^q)≠0 := by
    rw [←one_pow q,←add_pow_char]; exact pow_ne_zero q a
  have pb : (1-w^q)≠0 := by
    rw [←one_pow q,←sub_pow_char]; exact pow_ne_zero q b
  rw [Shift,not_ne_iff,←clear h odd hw br off,mul_eq_zero,or_iff_left (mul_ne_zero pa pb)]

omit [Finite K] [CharP K q] hq in
include odd hw in
theorem select (a : K) (below : q<p) (op : Odd p)
    {j : ℕ} (hj : j ∈ Ico 1 q) (oj : Odd j) (avoid : 2*q%p ≠ j) :
    project w p j (F q a) = (p:K)*((entry q j:K)*(-2)) := by
  have jp := (mem_Ico.mp hj).2.trans below
  have jn : 0≠j := by have := (mem_Ico.mp hj).1;omega
  have add (f g : K→K) : project w p j (fun x => f x+g x) =
      project w p j f + project w p j g := by
    simp only [project,add_div,sum_add_distrib]
  have sub (f g : K→K) : project w p j (fun x => f x-g x) =
      project w p j f - project w p j g := by
    simp only [project,sub_div,sum_sub_distrib]
  have f := funext (expand q a)
  rw [f,add,add,sub,project_value _ _ _ hw hp.out.pos jp,
    project_value _ _ _ hw hp.out.pos jp,monomial hw hp.out.pos jp,
    monomial hw hp.out.pos jp,low K below hj oj,high K below op odd (mem_Ico.mp hj).2 oj,
    Nat.zero_mod,ite_eq_right jn,ite_eq_right avoid,mul_zero,sub_zero,add_zero,add_zero]

theorem visible (full : Full p q) (below : q<p) (good : ¬(p=5 ∧ q=3))
    (off : br≠.axis) : Shift h br odd hw := by
  by_contra no
  let a : K := correction p q br
  have gone (u : K) (hu : IsPrimitiveRoot u p) : F q a u=0 :=
    (test h odd hu br off).mp (fun e => no
      (VariableOrbitRayShiftOrbit.visible h odd hu br full e hw))
  obtain ⟨j,hj,oj,avoid⟩ := index odd below good
  have e := vanishing hw _ gone j
  rw [select odd hw a below (hp.out.odd_of_ne_two h.odd.ne') hj oj avoid,
    F,one_pow,one_pow,neg_one odd] at e
  have np : (p:K)≠0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff K q,Nat.dvd_prime hp.out]
    exact not_or.mpr ⟨hq.out.ne_one,h.ne⟩
  have nc : (entry q j:K)≠0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff K q]
    exact entry_nonzero hj
  have nt : (2:K)≠0 := by
    have t := VariableOrbitRayShiftDouble.two_ne (K:=K) odd
    rw [map_ofNat] at t;exact t
  apply mul_ne_zero np (mul_ne_zero nc (neg_ne_zero.mpr nt))
  simpa only [sub_self,mul_zero,zero_mul,add_zero] using e

#print axioms clear
#print axioms test
#print axioms select
#print axioms visible
end
end Proofs.Beal.VariableOrbitRayShiftInfinity
