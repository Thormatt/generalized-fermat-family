module

public import Proofs.Beal.VariableOrbitOddDeepScalar
import Mathlib.Tactic

/-! # Small factors with every required residue in the deeper progression -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepDivisor
noncomputable section
set_option maxHeartbeats 900000
open Finset

variable {q : ℕ} [hq : Fact q.Prime]

def M (q : ℕ) := 2 * ∏ j ∈ (range q).erase 1, (1+(q-1)*j)

theorem cop (hl : 3<q) : (M q).Coprime q := by
  apply (Nat.coprime_two_left.mpr (hq.out.odd_of_ne_two (by omega))).mul_left
  apply Nat.Coprime.prod_left
  intro i hi
  obtain ⟨ne,lt⟩ := mem_erase.mp hi
  have l := mem_range.mp lt
  rw [Nat.coprime_comm,hq.out.coprime_iff_not_dvd,←ZMod.natCast_eq_zero_iff,
    Nat.cast_add,Nat.cast_mul,Nat.cast_sub hq.out.one_le,Nat.cast_one,ZMod.natCast_self]
  intro e
  have z : (i:ZMod q)=(↑(1:ℕ):ZMod q) := by rw [Nat.cast_one];linear_combination -e
  have := Nat.mod_eq_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp z) hq.out.one_lt
  rw [Nat.mod_eq_of_lt l] at this
  exact ne this

theorem four (hl : 3<q) : 4∣(q-1)*M q := by
  obtain ⟨k,hk⟩ := hq.out.odd_of_ne_two (by omega)
  unfold M
  rw [show q-1=2*k by omega]
  exact ⟨k * ∏ j ∈ (range q).erase 1, (1+2*k*j), by ring⟩

structure Divisors (q A : ℕ) [Fact q.Prime] : Prop where
  pos : 0<A
  dv : q-1∣A
  extra : ∃ h B : ℕ, A=h*B ∧ q-1∣B ∧ (h:ZMod q)≠1
  full : ∀ t : ZMod q, t≠0 → ∃ h B : ℕ, A=h*B ∧ q-1∣h ∧ B%(q-1)=1 ∧ (h:ZMod q)=t

omit hq in
private theorem remains (s : Finset ℕ) :
    (∏ j ∈ s, (1+(q-1)*j)) ≡ 1 [MOD q-1] := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]
  | @insert i s hi ih =>
    have t : 1+(q-1)*i ≡ 1 [MOD q-1] := by
      exact Nat.add_mul_mod_self_left 1 (q-1) i
    rw [prod_insert hi]
    simpa only [one_mul] using t.mul ih

omit hq in
private theorem factor {C : ℕ} (hl : 3<q) (res : C%(q-1)=1)
    (j : ℕ) (hj : j ∈ (range q).erase 1) :
    ∃ B : ℕ, (q-1)*M q*C=2*(q-1)*(1+(q-1)*j)*B ∧ B%(q-1)=1 := by
  let S := ((range q).erase 1).erase j
  have e : C ≡ 1 [MOD q-1] := by
    change C%(q-1)=1%(q-1)
    rw [Nat.mod_eq_of_lt (by omega : 1<q-1),res]
  refine ⟨(∏ i ∈ S, (1+(q-1)*i))*C,?_,?_⟩
  · rw [M,← mul_prod_erase _ (fun i : ℕ => 1+(q-1)*i) hj]
    unfold S
    ring
  · simpa only [one_mul] using Nat.mod_eq_of_modEq ((remains (q:=q) S).mul e)
      (by omega : 1*1<q-1)

theorem build (hl : 3<q) {C : ℕ} (pos : 0<C) (res : C%(q-1)=1) :
    Divisors q ((q-1)*M q*C) := by
  have h2 : (2:ZMod q)≠0 := by
    rw [←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  refine ⟨?_,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,?_,?_⟩
  · have u : 0<q-1 := by omega
    have v : 0<M q := mul_pos (by decide : 0<2)
      (prod_pos fun i _ => by exact Nat.add_pos_left Nat.one_pos _)
    exact mul_pos (mul_pos u v) pos
  · obtain ⟨B,eq,_⟩ := factor hl res 2 (mem_erase.mpr ⟨by decide,mem_range.mpr (by omega)⟩)
    refine ⟨1+(q-1)*2,(q-1)*(2*B),by rw [eq];ring,dvd_mul_right _ _,?_⟩
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hq.out.one_le,Nat.cast_one,ZMod.natCast_self,
      Nat.cast_two]
    intro e
    exact h2 (by linear_combination -e)
  · intro t nt
    let x := t/2 + 1
    have hx : x ≠ 1 := fun h => (div_ne_zero nt h2) (add_eq_right.mp h)
    have hm : x.val ∈ (range q).erase 1 := by
      refine mem_erase.mpr ⟨?_,mem_range.mpr (ZMod.val_lt x)⟩
      intro e
      apply hx
      simpa using congrArg (fun a : ℕ => (a:ZMod q)) e
    obtain ⟨B,eq,v⟩ := factor hl res x.val hm
    refine ⟨2*(q-1)*(1+(q-1)*x.val),B,eq,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,v,?_⟩
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hq.out.one_le,
      Nat.cast_one,ZMod.natCast_self,ZMod.natCast_zmod_val,Nat.cast_two]
    unfold x
    field_simp
    ring

#print axioms cop
#print axioms four
#print axioms build

end
end Proofs.Beal.VariableOrbitOddDeepDivisor
