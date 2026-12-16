module

public import Proofs.Beal.VariableOrbitOddDeepFamily
import all Proofs.Beal.VariableOrbitOddDeepScalar
import Mathlib.Tactic

/-! # The two explicit candidates for the unconditional divisibility progression -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepExplicit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitOddDeepFamily (Line)
open VariableOrbitOddDeepProgression (On Offsets)
open VariableOrbitOddDeepScalar (residue modulus)
open VariableOrbitOddDeepDivisor (M)
open VariableOrbitRayShiftScalar (fermat)
open VariableOrbitOddDeepAudit (Forces Candidates)
variable {q c : ℕ} [hq : Fact q.Prime]
open VariableOrbitOddDeepScalar (succ coprime mod_dvd nz cancel)

private theorem pick {M : ℕ} (hl : 3<q) (cop : M.Coprime q) (B : ZMod (q^2)) :
    ∃ c : ℕ, (c=1 ∨ c=(q-1)^2+1) ∧ 0<c ∧ c%(q-1)=1 ∧ (c:ZMod q)≠0 ∧ (residue q M c:ZMod (q^2))≠B := by
  let a := (q-1)^2+1
  have pa : 0<a := Nat.succ_pos _
  have one : 1<q-1 := by omega
  have am : a%(q-1)=1 := by
    rw [show a=1+(q-1)*(q-1) by unfold a; ring,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt one]
  have av : (a:ZMod q)=2 := by
    rw [show a=(q-1)^2+1 from rfl,Nat.cast_add,Nat.cast_pow,
      Nat.cast_sub hq.out.one_le,Nat.cast_one,ZMod.natCast_self]
    ring
  by_cases h : (residue q M 1:ZMod (q^2))=B
  · refine ⟨a,Or.inr rfl,pa,am,?_,?_⟩
    · rw [av,←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    intro f
    have e := ((ZMod.natCast_eq_natCast_iff _ _ _).mp (f.trans h.symm)).add_right 1
    rw [succ (nz cop) pa,succ (nz cop) Nat.one_pos] at e
    have ec := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (cancel cop e)
    rw [av,Nat.cast_one] at ec
    exact one_ne_zero (α:=ZMod q) (by linear_combination ec)
  · exact ⟨1,Or.inl rfl,Nat.one_pos,Nat.mod_eq_of_lt one,by simp,h⟩


theorem fixed (hl : 3<q) (nw : (fermat 2 q:ZMod q)≠0)
    (hc : 0<c) (cm : c%(q-1)=1) (cn : (c:ZMod q)≠0)
    (off : (residue q (M q) c:ZMod (q^2))≠ -((2:ZMod (q^2))^(q-1))^2) :
    Offsets q c := by
  have cop := VariableOrbitOddDeepDivisor.cop hl
  refine ⟨hc,cm,coprime (nz cop) hc,?_⟩
  intro p hp lt cls
  let _ : Fact p.Prime := ⟨hp⟩
  have sq := cls.of_dvd (mod_dvd (q:=q) (M:=M q))
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr sq
  have red : (p:ZMod q)= -1 := by
    have a := (sq.of_dvd (dvd_pow_self q (by decide : 2≠0))).add_right 1
    rw [succ (nz cop) hc] at a
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr a
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,ZMod.natCast_self,zero_mul] at e
    exact eq_neg_of_add_eq_zero_left e
  have h2 : 2<q := by omega
  constructor
  · rw [VariableOrbitProgressionExceptions.criterion h2 red]
    refine ⟨?_,?_,by rwa [eq]⟩
    · rw [←show ((2:ℕ):ZMod (q^2))=2 from Nat.cast_two,VariableOrbitUniversalScalar.expansion
        (Nat.coprime_two_left.mpr (hq.out.odd_of_ne_two h2.ne')) (by decide)]
      exact (VariableOrbitUniversalScalar.vanish _).not.mpr nw
    intro f
    have a : p+1 ≡ 0 [MOD q^2] := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_one,Nat.cast_zero,f,
        neg_add_cancel]
    have b := (sq.symm.add_right 1).trans a
    rw [succ (nz cop) hc] at b
    exact cn ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.modEq_zero_iff_dvd.mp
      (cancel cop (d:=0) (by simpa using b))))
  · have four := VariableOrbitOddDeepDivisor.four hl
    have dv : 4∣modulus q (M q) := four.trans ⟨q^2*(q-1),by unfold modulus;ring⟩
    have a := (cls.of_dvd dv).add_right 1
    rw [succ (nz cop) hc] at a
    have b : 4∣p+1 := Nat.modEq_zero_iff_dvd.mp
      (a.trans (Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left four c) q)))
    exact VariableOrbitProgressionOrder.odd h2 lt (by omega) red


theorem line (hl : 3<q) (nw : (fermat 2 q:ZMod q)≠0) :
    ∃ c : ℕ, (c=1 ∨ c=(q-1)^2+1) ∧ Line q c := by
  obtain ⟨c,choices,hc,cm,cn,off⟩ := pick hl (VariableOrbitOddDeepDivisor.cop hl)
    (-((2:ZMod (q^2))^(q-1))^2)
  have v := fixed hl nw hc cm cn off
  have e := VariableOrbitOddDeepOrder.every hl nw v
  have h := VariableOrbitOddDeepAudit.many hl v
  exact ⟨c,choices,v,e,VariableOrbitOddDeepLines.exact_set hl nw v,h,
    VariableOrbitOddDeepOrder.orders h e⟩

theorem effect (hl : 3<q) (nw : (fermat 2 q:ZMod q)≠0) (off : Offsets q c) :
    Set.Infinite {p : ℕ | p.Prime ∧ On q c p} ∧
    ∀ p : ℕ, p.Prime → On q c p → q < p ∧ Forces p q := by
  constructor
  · apply (VariableOrbitOddDeepProgression.infinite hl off).mono
    intro p hp
    exact ⟨hp.1,hp.2.2⟩
  intro p pr e
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨h,test,_⟩ := VariableOrbitOddDeepOrder.every hl nw off p e
  exact ⟨h.1,test.2.2.2.2.1⟩

theorem nonzero (hl : 3<q) (two : (2:ZMod (q^2))^(q-1)≠1) :
    (fermat 2 q:ZMod q) ≠ 0 := by
  have t := VariableOrbitUniversalScalar.expansion
    (Nat.coprime_two_left.mpr (hq.out.odd_of_ne_two (by omega))) (by decide)
  rw [Nat.cast_two] at t
  exact fun h => two (t.trans ((VariableOrbitUniversalScalar.vanish _).mpr h))

#print axioms line
#print axioms effect

end
end Proofs.Beal.VariableOrbitOddDeepExplicit
