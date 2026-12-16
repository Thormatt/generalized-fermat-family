module

public import Proofs.Beal.VariableOrbitHalfProgression
public import Proofs.Beal.VariableOrbitResidueFermat
import Mathlib.Tactic

/-! # Admissible prime progressions for every permitted pair of digits -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitResidueCRT
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitHalfAdmissible (P Admissible residues equation)
open VariableOrbitHalfProgression (Family)
open VariableOrbitHalfCRT (Classes)
open VariableOrbitChainAdmissible (M)
open VariableOrbitChainSign (Avoid)
open VariableOrbitResidueCount (Good)
open VariableOrbitResidueFermat (lift reduce)
open VariableOrbitSlopeQuotient (π)
variable {q b ℓ : ℕ} [hq : Fact q.Prime] {x d : ZMod q}

theorem admissible (large : 7≤q) (red : Avoid (-(b:ZMod q))) {u : ZMod ℓ}
    (hu : Avoid u) (h : Classes q ℓ b u) : Admissible q b := by
  apply VariableOrbitHalfAdmissible.admissible large h.1
  intro l pr big le
  let _ : Fact l.Prime := ⟨pr⟩
  rcases le.eq_or_lt with rfl|lt
  · exact red
  by_cases eq : l=ℓ
  · subst l
    rwa [h.2.2.1]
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

structure Line (q b : ℕ) [Fact q.Prime] (x d : ZMod q) : Prop where
  start : 2*q+3<b
  big : q^(q-2)≤b
  data : Family q b (lift x d)

theorem build (large : 7≤q) (h : Good x) (d : ZMod q) (N : ℕ) :
    ∃ b, N<b ∧ b.Prime ∧ Line q b x d := by
  obtain ⟨ℓ,pr,lo,hi⟩ := VariableOrbitProgressionBertrand.pick (by omega : 5≤q)
  let _ : Fact ℓ.Prime := ⟨pr⟩
  obtain ⟨u,hu,ns⟩ := VariableOrbitChainSign.choose (by omega : 3<ℓ)
  obtain ⟨b,gt,hb,initial,cls⟩ := VariableOrbitHalfCRT.prescribe lo hi (by omega)
    (VariableOrbitResidueFermat.unit h d) hu.1 (max N (max (2*q+3) (q^(q-2))))
  have mod := cls.1
  have red : -(b:ZMod q)=x := by rw [←map_natCast (π q),initial,reduce,neg_neg]
  have side := VariableOrbitHalfTrace.propagate lo cls
  refine ⟨b,by omega,hb,by omega,by omega,by omega,mod,
    fun n => ⟨(side n).1,(side n).2.1⟩,admissible large (by rw [red];exact h.1) hu cls,?_,?_⟩
  · intro n
    rw [residues mod q n (show q^2 ∣ M q from
      dvd_mul_of_dvd_left (dvd_mul_left _ 16) _),initial]
  intro n _
  have s : q < P q b n := by
    rw [equation mod]
    exact lt_of_lt_of_le (by omega : q<b) (Nat.le_add_right _ _)
  exact VariableOrbitHalfTrace.trace large lo hi ns s (side n)

theorem infinite (large : 7≤q) (h : Good x) (d : ZMod q) :
    {b : ℕ | b.Prime ∧ Line q b x d}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨b,gt,hb,line⟩ := build large h d N
  exact ⟨b,⟨hb,line⟩,gt⟩

#print axioms admissible
#print axioms build
#print axioms infinite

end
end Proofs.Beal.VariableOrbitResidueCRT
