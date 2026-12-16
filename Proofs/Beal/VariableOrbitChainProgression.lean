module

public import Proofs.Beal.VariableOrbitChainAdmissible
public import Proofs.Beal.VariableOrbitProgressionBertrand
import Mathlib.Tactic

/-! # Admissible linear forms for an arbitrary lift of negative one -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitChainProgression
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitChainAdmissible (P S R M Admissible residues equation small)
open VariableOrbitChainMoment (Pattern)
open VariableOrbitChainSign (Avoid)
open VariableOrbitSafeTrace (moment)
open VariableOrbitProgressionExceptions (reduction)
variable {q b ℓ : ℕ} [hq : Fact q.Prime]
local notation "Q" => ZMod (q^2)

structure Family (q b : ℕ) (x : ZMod (q^2)) : Prop where
  start : q<b
  mod : b%16=11
  allowed : Admissible q b
  residue : ∀ n, (P q b n:ZMod (q^2))=x
  trace : ∀ n, ∀ [Fact (Nat.Prime (P q b n))], moment (P q b n) q ≠0

omit hq in
theorem propagate (lo : ℓ<q) [Fact ℓ.Prime] {u : ZMod ℓ} (h : Pattern b q u) (n : ℕ) :
    Pattern (P q b n) q u := by
  refine ⟨?_,?_,?_⟩
  · have e := residues h.1 q n (show 16∣M q by
      exact dvd_mul_of_dvd_left (dvd_mul_right 16 (q^2)) _)
    exact Eq.trans (show P q b n%16=b%16 from (ZMod.natCast_eq_natCast_iff _ _ _).mp e) h.1
  · rw [residues h.1 q n (small ℓ Fact.out lo.le),h.2.1]
  intro i pr lt ne nl
  rw [residues h.1 q n (small i pr lt.le),h.2.2 i pr lt ne nl]

theorem admissible (large : 7≤q) (red : (b:ZMod q)= -1) {u : ZMod ℓ}
    (hu : Avoid u) (h : Pattern b q u) : Admissible q b := by
  apply VariableOrbitChainAdmissible.admissible large h.1
  intro l pr big le
  let _ : Fact l.Prime := ⟨pr⟩
  rcases le.eq_or_lt with rfl|lt
  · rw [red,neg_neg]
    exact VariableOrbitChainSign.one (by omega)
  by_cases eq : l=ℓ
  · subst l
    rw [h.2.1]
    exact hu
  rw [h.2.2 l pr lt big.ne' eq]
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

theorem build (large : 7≤q) {x : Q} (red : reduction q x= -1) (N : ℕ) :
    ∃ b, N<b ∧ b.Prime ∧ Family q b x := by
  obtain ⟨ℓ,pr,lo,hi⟩ := VariableOrbitProgressionBertrand.pick (by omega : 5≤q)
  let _ : Fact ℓ.Prime := ⟨pr⟩
  obtain ⟨u,hu,force⟩ := VariableOrbitChainMoment.choose (by omega) lo hi
  obtain ⟨b,gt,hb,mod,x0,v,others⟩ := VariableOrbitChainCRT.prescribe lo (by omega)
    (VariableOrbitProgressionExceptions.unit red) hu.1 (max N q)
  have h : Pattern b q u := ⟨mod,v,others⟩
  have cls : (b:ZMod q)= -1 := by rw [←map_natCast (reduction q),x0,red]
  refine ⟨b,by omega,hb,by omega,mod,admissible large cls hu h,?_,?_⟩
  · intro n
    rw [residues mod q n (show q^2 ∣ M q from
      dvd_mul_of_dvd_left (dvd_mul_left _ 16) _),x0]
  intro n _
  exact force _ (propagate lo h n)

theorem infinite (large : 7≤q) {x : Q} (red : reduction q x= -1) :
    {b : ℕ | b.Prime ∧ Family q b x}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨b,gt,hb,h⟩ := build large red N
  exact ⟨b,⟨hb,h⟩,gt⟩

#print axioms propagate
#print axioms admissible
#print axioms build
#print axioms infinite

end
end Proofs.Beal.VariableOrbitChainProgression
