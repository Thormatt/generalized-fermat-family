module

public import Proofs.Beal.VariableOrbitOddMomentGridBlock
public import Proofs.Beal.VariableOrbitOddMomentSmooth
import Mathlib.Tactic

/-! # Soundness of a finite tower cut -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentGridSound
open VariableOrbitOddMomentGrid VariableOrbitOddMomentGridNat
open VariableOrbitOddMomentGridBlock VariableOrbitOddMomentGridTest
open VariableOrbitOddMomentCarry (row span)
open VariableOrbitOddMomentNatural (traceAt cast_trace)
open VariableOrbitOddMomentFinite (lookup scale)
open VariableOrbitOddMomentCycle (Balanced)
open VariableOrbitOddMomentSmooth (Data)
open VariableOrbitOddMomentFloor (pre)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {p q A H a : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {l d : ZMod q} {up add : Bool}

omit hp hq in
theorem rem {n : ℕ} (e : 0<n) (pos : 0<p%n) : (p-1)%n=p%n-1 := by
  have f : p-1=p%n-1+n*(p/n) := by have := Nat.mod_add_div p n; omega
  rw [f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by have := Nat.mod_lt p e; omega)]

theorem witness (qs : q=5 ∨ q=7) (lt : q<p) (data : Data p q A H a up add)
    (nl : l≠0) (ne : l≠1) (ok : test q up add l.val d.val = true) :
    let P := pre (row (p%span q) l d)
    Balanced P ∧
    (add=false → P (span q-1)=0 ∧ P ((p-1)%span q)=P (p%span q)) ∧
    ∃ r m : ℕ, 0<r ∧ r∣q-1 ∧ 0<m ∧ m<q ∧
      tower q P up add (A%(q-1)) ((H/r)%(q*m*(q-1))) ((a*r)%(m*(q-1))) m ≠ 0 ∧
      block q P up add (A%(q-1)) ((a*r)%(m*(q-1))) m = 0 := by
  let P := pre (row (p%span q) l d)
  let T := traceAt q (p%span q) l.val d.val
  let c := 1-l^(p%span q)
  have cn : c ≠ 0 := sub_ne_zero.mpr (scale lt nl ne).symm
  have eq (i) : (T i:ZMod q) = P i*c := by
    have n : (l.val:ZMod q) ≠ 0 := by rwa [ZMod.natCast_zmod_val]
    have g : (l.val:ZMod q)^(p%span q) ≠ 1 := by
      rw [ZMod.natCast_zmod_val]; exact scale lt nl ne
    have z := cast_trace (d:=d.val) n g i
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at z
    exact z
  have pm : p%span q = conductor q up add := data.pmod
  have am : A%(q-1) = quotient q up add := data.amod
  have po : 0 < p%span q := by
    rw [pm]; rcases qs with rfl|rfl <;> cases up <;> cases add <;> decide
  simp only [test,←pm,Bool.and_eq_true] at ok
  obtain ⟨⟨bal,edge⟩,res⟩ := ok
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have v := lookup bal hi
    have z : column q T i (q-1) = 0 := beq_iff_eq.mp v
    apply (mul_eq_zero.mp _).resolve_right cn
    rw [←cast_column eq,z,Nat.cast_zero]
  · intro h
    simp only [h,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at edge
    have y : T (span q-1)=0 := edge.1
    have z : T (p%span q-1) = T (p%span q) := edge.2
    rw [rem (VariableOrbitOddMomentCarry.span_pos q) po]
    constructor
    · apply (mul_eq_zero.mp _).resolve_right cn
      rw [←eq,y,Nat.cast_zero]
    · apply mul_right_cancel₀ cn
      rw [←eq,←eq,z]
  · obtain ⟨r,m,rp,rd,mp,mq,b,z⟩ := hit (T:=T) qs data.prime data.aux data.dv data.cop res
    refine ⟨r,m,rp,rd,mp,mq,?_,?_⟩ <;> rw [am]
    · intro h
      have f := cast_band eq up add (quotient q up add) (H/r%(q*m*(q-1))) (a*r%(m*(q-1))) m
      change tower q P up add _ _ _ _ = 0 at h
      rw [h,zero_mul,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,
        sumBand,Nat.mod_mod] at f
      exact b f
    · apply (mul_eq_zero.mp _).resolve_right cn
      rw [←cast_box eq,z,Nat.cast_zero]

#print axioms witness

end Proofs.Beal.VariableOrbitOddMomentGridSound
