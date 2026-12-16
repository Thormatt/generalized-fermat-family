module

public import Proofs.Beal.VariableOrbitProgressionOrder
public import Proofs.Beal.VariableOrbitProgressionExceptions
public import Proofs.Beal.VariableOrbitUniversalScalar
import Mathlib.Tactic

/-! # Preserving all three scalar tests on a deeper progression

Two offsets suffice. They agree modulo q−1, but give distinct lifts
of −1 modulo q², both different from −1. Only one of the two lifts
can be the exceptional ramified residue.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepScalar
noncomputable section
set_option maxHeartbeats 900000

open VariableOrbitRayShiftScalar (fermat)
open VariableSlope (ScalarTests)
variable {q M c d : ℕ} [hq : Fact q.Prime]

def modulus (q M : ℕ) := (q*(q-1))^2*M

def residue (q M c : ℕ) := q*(q-1)*M*c-1

private theorem succ (pos : 0<M) (hc : 0<c) :
    residue q M c + 1 = q*((q-1)*M*c) := by
  have h : 0<q-1 := Nat.sub_pos_of_lt hq.out.one_lt
  have g := hq.out.pos
  rw [residue,Nat.sub_add_cancel (by positivity : 0<q*(q-1)*M*c)]
  ring

private theorem coprime (pos : 0<M) (hc : 0<c) :
    (residue q M c).Coprime (modulus q M) := by
  have a : (residue q M c).Coprime (residue q M c+1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  rw [succ pos hc] at a
  unfold modulus
  exact (Nat.Coprime.of_dvd_right (by exact ⟨M*c,by ring⟩) a).pow_right 2 |>.mul_right
    (Nat.Coprime.of_dvd_right (by exact ⟨q*(q-1)*c,by ring⟩) a)

omit hq in
private theorem mod_dvd : q^2 ∣ modulus q M := by
  rw [modulus,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private theorem nz (cop : M.Coprime q) : 0<M := by
  by_contra! e
  rw [show M=0 by omega,Nat.coprime_zero_left] at cop
  exact hq.out.ne_one cop

private theorem cancel (cop : M.Coprime q)
    (e : q*((q-1)*M*c) ≡ q*((q-1)*M*d) [MOD q^2]) :
    c ≡ d [MOD q] := by
  have h := e.cancel_left_div_gcd (by exact pow_pos hq.out.pos 2)
  rw [Nat.gcd_eq_right (dvd_pow_self q (by decide : 2≠0)),sq,
    Nat.mul_div_cancel_left _ hq.out.pos] at h
  have t : q.Coprime (q-1) := by
    have a : (q-1).Coprime ((q-1)+1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rw [Nat.sub_add_cancel hq.out.one_le] at a
    exact a.symm
  exact h.cancel_left_of_coprime (t.mul_right cop.symm)

private theorem select (hl : 3<q) (cop : M.Coprime q) (B : ZMod (q^2)) :
    ∃ c : ℕ, 0<c ∧ c%(q-1)=1 ∧ (c:ZMod q)≠0 ∧ (residue q M c:ZMod (q^2))≠B := by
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
  · refine ⟨a,pa,am,?_,?_⟩
    · rw [av,←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    intro f
    have e := ((ZMod.natCast_eq_natCast_iff _ _ _).mp (f.trans h.symm)).add_right 1
    rw [succ (nz cop) pa,succ (nz cop) Nat.one_pos] at e
    have ec := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (cancel cop e)
    rw [av,Nat.cast_one] at ec
    exact one_ne_zero (α:=ZMod q) (by linear_combination ec)
  · exact ⟨1,Nat.one_pos,Nat.mod_eq_of_lt one,by simp,h⟩

theorem choose (hl : 3<q) (cop : Nat.Coprime M q) (nw : (fermat 2 q:ZMod q)≠0) :
    ∃ c : ℕ, 0<c ∧ c%(q-1)=1 ∧ (residue q M c).Coprime (modulus q M) ∧
      ∀ (p : ℕ), p.Prime → q<p → p ≡ residue q M c [MOD modulus q M] →
        ScalarTests p q ∧ (4∣(q-1)*M → Odd (orderOf (q:ZMod p))) := by
  obtain ⟨c,hc,cm,cn,off⟩ := select hl cop (-((2:ZMod (q^2))^(q-1))^2)
  refine ⟨c,hc,cm,coprime (nz cop) hc,?_⟩
  intro p hp lt cls
  let _ : Fact p.Prime := ⟨hp⟩
  have sq := cls.of_dvd (mod_dvd (q:=q) (M:=M))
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
  · intro four
    have dv : 4∣modulus q M := four.trans ⟨q^2*(q-1),by unfold modulus;ring⟩
    have a := (cls.of_dvd dv).add_right 1
    rw [succ (nz cop) hc] at a
    have b : 4∣p+1 := Nat.modEq_zero_iff_dvd.mp
      (a.trans (Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left four c) q)))
    exact VariableOrbitProgressionOrder.odd h2 lt (by omega) red

#print axioms choose

end
end Proofs.Beal.VariableOrbitOddDeepScalar
