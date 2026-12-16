module

public import Proofs.Beal.VariableOrbitHalfTrace
public import Proofs.Beal.VariableOrbitProgressionBertrand
import Mathlib.Tactic

/-! # Admissible prime-chain progressions with index two for every right prime from seven -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitHalfProgression
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitHalfAdmissible (P S R Admissible residues equation)
open VariableOrbitChainAdmissible (M)
open VariableOrbitHalfCRT (Classes)
open VariableOrbitChainSign (Avoid)
open VariableOrbitSafeTrace (moment)
open VariableOrbitProgressionExceptions (reduction)
variable {q b ℓ : ℕ} [hq : Fact q.Prime]
local notation "Q" => ZMod (q^2)

structure Family (q b : ℕ) (x : ZMod (q^2)) : Prop where
  start : q<b
  mod : b%8=7
  side : ∀ n, P q b n%8=7 ∧ q-1 ∣ P q b n+1
  allowed : Admissible q b
  residue : ∀ n, (P q b n:ZMod (q^2))=x
  trace : ∀ n, ∀ [Fact (Nat.Prime (P q b n))], moment (P q b n) q ≠0

theorem admissible (large : 7≤q) (red : (b:ZMod q)= -1) {u : ZMod ℓ}
    (hu : Avoid u) (h : Classes q ℓ b u) : Admissible q b := by
  apply VariableOrbitHalfAdmissible.admissible large h.1
  intro l pr big le
  let _ : Fact l.Prime := ⟨pr⟩
  rcases le.eq_or_lt with rfl|lt
  · rw [red,neg_neg]
    exact VariableOrbitChainSign.one (by omega)
  by_cases eq : l=ℓ
  · subst l
    rw [h.2.2.1]
    exact hu
  rw [h.2.2.2 l pr lt eq]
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
  obtain ⟨u,hu,ns⟩ := VariableOrbitChainSign.choose (by omega : 3<ℓ)
  obtain ⟨b,gt,hb,x0,h⟩ := VariableOrbitHalfCRT.prescribe lo hi (by omega)
    (VariableOrbitProgressionExceptions.unit red) hu.1 (max N q)
  have mod := h.1
  have cls : (b:ZMod q)= -1 := by rw [←map_natCast (reduction q),x0,red]
  have prop := VariableOrbitHalfTrace.propagate lo h
  refine ⟨b,by omega,hb,by omega,mod,fun n => ⟨(prop n).1,(prop n).2.1⟩,
    admissible large cls hu h,?_,?_⟩
  · intro n
    rw [residues mod q n (show q^2 ∣ M q from
      dvd_mul_of_dvd_left (dvd_mul_left _ 16) _),x0]
  intro n _
  have s : q < P q b n := by rw [equation mod]; exact lt_of_lt_of_le (by omega : q<b) (Nat.le_add_right _ _)
  exact VariableOrbitHalfTrace.trace large lo hi ns s (prop n)

theorem infinite (large : 7≤q) {x : Q} (red : reduction q x= -1) :
    {b : ℕ | b.Prime ∧ Family q b x}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨b,gt,hb,h⟩ := build large red N
  exact ⟨b,⟨hb,h⟩,gt⟩

#print axioms admissible
#print axioms build
#print axioms infinite

end
end Proofs.Beal.VariableOrbitHalfProgression
