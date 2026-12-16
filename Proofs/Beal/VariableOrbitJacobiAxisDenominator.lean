module

public import Proofs.Beal.VariableOrbitJacobiUniform
public import Proofs.Beal.VariableOrbitJacobiAxisOrbit
import Mathlib.Tactic

/-! # Odd residue degree removes the extra denominators through conductor 47 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisDenominator
open VariableOrbitJacobiLinear (Certificate)
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "U" => (ZMod p)ˣ

omit hq in
theorem opposite {m : ℕ} (large : 2<p) (ord : orderOf (q:P)=d) (hd : Odd d)
    (raw : q^m%p=p-1) : False := by
  have neg : (q:P)^m= -1 := by
    apply ZMod.val_injective p
    rw [←Nat.cast_pow,ZMod.val_natCast,ZMod.val_neg_of_ne_zero (1:P),ZMod.val_one,raw]
  have e : (1:P)= -1 := by
    rw [←hd.neg_one_pow (α:=P),←neg,pow_right_comm,
      (IsPrimitiveRoot.iff_orderOf.mpr ord).pow_eq_one,one_pow]
  have h := add_neg_cancel (1:P)
  rw [←e,one_add_one_eq_two] at h
  exact VariableOrbitJacobiRowTest.two (hp.out.odd_of_ne_two large.ne') h

theorem primes (large : 2<p) (small : p≤47) :
    p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨
      p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 := by
  have h : ∀ n : Fin 48, 2<n.val → n.val.Prime →
      n.val=3 ∨ n.val=5 ∨ n.val=7 ∨ n.val=11 ∨ n.val=13 ∨ n.val=17 ∨ n.val=19 ∨
      n.val=23 ∨ n.val=29 ∨ n.val=31 ∨ n.val=37 ∨ n.val=41 ∨ n.val=43 ∨ n.val=47 := by decide +kernel
  exact h ⟨p,by omega⟩ large hp.out

theorem certificate (large : 2<p) (small : p≤47) (ne : p≠q) (odd : Odd q)
    (ord : orderOf (q:P)=d) (hd : Odd d) (extra : p=23 → q≠3) :
    ∃ W : ℕ → ℕ, Certificate q (-1:U) W := by
  have two : q≠2 := by obtain ⟨k,e⟩ := odd;omega
  rcases primes large small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,VariableOrbitJacobiUniform.conductor_3 hq.out.not_dvd_one⟩
  · refine ⟨_,VariableOrbitJacobiUniform.conductor_5 ?_⟩
    rw [show 10=2*5 from rfl,
      hq.out.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 5)]
    exact not_or.mpr ⟨two,ne.symm⟩
  · refine ⟨_,VariableOrbitJacobiUniform.conductor_7 ?_⟩
    rw [show 14=2*7 from rfl,
      hq.out.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 7)]
    exact not_or.mpr ⟨two,ne.symm⟩
  · refine ⟨_,VariableOrbitJacobiUniform.conductor_11 ?_⟩
    rw [show 22=2*11 from rfl,
      hq.out.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 11)]
    exact not_or.mpr ⟨two,ne.symm⟩
  · refine ⟨_,VariableOrbitJacobiUniform.conductor_13 ?_⟩
    rw [show 26=2*13 from rfl,
      hq.out.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 13)]
    exact not_or.mpr ⟨two,ne.symm⟩
  · refine ⟨_,VariableOrbitJacobiUniform.conductor_17 ?_⟩
    rw [show 34=2*17 from rfl,
      hq.out.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 17)]
    exact not_or.mpr ⟨two,ne.symm⟩
  · refine ⟨_,VariableOrbitJacobiUniform.conductor_19 ?_⟩
    rw [show 38=2*19 from rfl,
      hq.out.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 19)]
    exact not_or.mpr ⟨two,ne.symm⟩
  · refine ⟨_,VariableOrbitJacobiUniform.conductor_23 ?_⟩
    have away3 : q≠3 := fun e => extra rfl e
    rw [show 138=2*3*23 from rfl,
      hq.out.dvd_mul,
      hq.out.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 23)]
    exact not_or.mpr ⟨(not_or.mpr ⟨two,away3⟩),ne.symm⟩
  · refine ⟨_,VariableOrbitJacobiUniform.conductor_29 ?_⟩
    rw [show 116=2*2*29 from rfl,
      hq.out.dvd_mul,
      hq.out.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 29)]
    exact not_or.mpr ⟨(not_or.mpr ⟨two,two⟩),ne.symm⟩
  · refine ⟨_,VariableOrbitJacobiUniform.conductor_31 ?_⟩
    have away3 : q≠3 := by
      intro e
      subst q
      exact opposite (m:=15) (by decide) ord hd (by decide +kernel)
    rw [show 558=2*3*3*31 from rfl,
      hq.out.dvd_mul,
      hq.out.dvd_mul,
      hq.out.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 31)]
    exact not_or.mpr ⟨(not_or.mpr ⟨(not_or.mpr ⟨two,away3⟩),away3⟩),ne.symm⟩
  · refine ⟨_,VariableOrbitJacobiUniform.conductor_37 ?_⟩
    rw [show 2738=2*37*37 from rfl,
      hq.out.dvd_mul,
      hq.out.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 37)]
    exact not_or.mpr ⟨(not_or.mpr ⟨two,ne.symm⟩),ne.symm⟩
  · refine ⟨_,VariableOrbitJacobiUniform.conductor_41 ?_⟩
    have away11 : q≠11 := by
      intro e
      subst q
      exact opposite (m:=20) (by decide) ord hd (by decide +kernel)
    rw [show 902=2*11*41 from rfl,
      hq.out.dvd_mul,
      hq.out.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 41)]
    exact not_or.mpr ⟨(not_or.mpr ⟨two,away11⟩),ne.symm⟩
  · refine ⟨_,VariableOrbitJacobiUniform.conductor_43 ?_⟩
    have away211 : q≠211 := by
      intro e
      subst q
      exact opposite (m:=7) (by decide) ord hd (by decide +kernel)
    rw [show 18146=2*43*211 from rfl,
      hq.out.dvd_mul,
      hq.out.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 43),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 211)]
    exact not_or.mpr ⟨(not_or.mpr ⟨two,ne.symm⟩),away211⟩
  · refine ⟨_,VariableOrbitJacobiUniform.conductor_47 ?_⟩
    have away5 : q≠5 := by
      intro e
      subst q
      exact opposite (m:=23) (by decide) ord hd (by decide +kernel)
    have away139 : q≠139 := by
      intro e
      subst q
      exact opposite (m:=23) (by decide) ord hd (by decide +kernel)
    rw [show 65330=2*5*47*139 from rfl,
      hq.out.dvd_mul,
      hq.out.dvd_mul,
      hq.out.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 47),
      Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 139)]
    exact not_or.mpr ⟨(not_or.mpr ⟨(not_or.mpr ⟨two,away5⟩),ne.symm⟩),away139⟩

#print axioms opposite
#print axioms primes
#print axioms certificate
end
end Proofs.Beal.VariableOrbitJacobiAxisDenominator
