module

public import Proofs.Beal.VariableOrbitOddMomentNatural
import Mathlib.Tactic

/-! # Adaptive checks on residue classes of the conductor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentFinite
open Finset VariableOrbitOddMoment VariableOrbitOddMomentFold VariableOrbitOddMomentCarry
open VariableOrbitOddMomentNatural VariableOrbitOddMomentPeriod
open VariableOrbitOddMomentSpecial VariableOrbitOddMomentPower
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

def all (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => all f n && f n

def excluded (q m b : ℕ) : Bool :=
  (m%3 == 0 && b%3 == 0) || (span q*m%(q*q) == 0 && (b+1)%(q*q) == 0)

def read (q a l d m code i : ℕ) : Bool :=
  let b := a+span q*i
  let k := code / (256^i) % 256
  excluded q m b || (k != 0 && m%k == 0 && cutAt q a l d b k != 0)

def check (q B a l d : ℕ) (c : ℕ × ℕ) : Bool :=
  (l==q-1 && d==0) || startAt q a l d != 0 ||
  (c.1 != 0 && B%c.1 == 0 && all (read q a l d c.1 c.2) c.1)

def batch (q B a : ℕ) (c : ℕ → ℕ → ℕ × ℕ) : Bool :=
  all (fun l => all (fun d => check q B a (l+2) d (c (l+2) d)) q) (q-2)

theorem lookup {f : ℕ → Bool} {i n : ℕ} (h : all f n = true) (lt : i<n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all,Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with hlt|rfl
    · exact ih h.1 hlt
    · exact h.2

variable {p q B : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (lt : q < p) (large : 2 < q)
    (ok : (p+1)%(q*q) ≠ 0) (cp : B.Coprime p)
    {l d : ZMod q}

theorem scale (lt : q < p) (nl : l ≠ 0) (hl : l ≠ 1) :
    l^(p%span q)≠1 := by
  have x (n : ℕ) : l^n=l^(n%(q-1)) := by
    conv_lhs => rw [←Nat.mod_add_div n (q-1)]
    rw [pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one nl,one_pow,mul_one]
  rw [x,span,Nat.mod_mul_left_mod,←x]
  exact lift_ne lt hl

include lt large ok cp in
theorem sound {c : ℕ × ℕ} (nl : l ≠ 0) (hl : l ≠ 1)
    (h : Test p (row (p%span q) l d))
    (w : check q B (p%span q) l.val d.val c = true) : ZeroDigit l d := by
  have nl' : (l.val:ZMod q)≠0 := by rwa [ZMod.natCast_zmod_val]
  have s : (l.val:ZMod q)^(p%span q)≠1 := by
    rw [ZMod.natCast_zmod_val]
    exact scale lt nl hl
  have na : 0<p%span q := by
    have u := subcase (q:=q) q lt (dvd_mul_right _ _) hq.out.one_lt
    exact Nat.pos_of_ne_zero (fun e => u (by rw [e,Nat.zero_mod]))
  simp only [check,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at w
  rcases w with (⟨u,v⟩|g)|⟨⟨n,m⟩,e⟩
  · refine ⟨ZMod.val_injective q (by rw [v,ZMod.val_zero]), Or.inr (Or.inr ?_)⟩
    have t := ZMod.natCast_zmod_val l
    rw [u,Nat.cast_sub hq.out.one_lt.le,Nat.cast_one,ZMod.natCast_self,zero_sub] at t
    exact t.symm
  · have t := cast_start (d:=d.val) nl' s
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,first_reduced na nl hl h,
      zero_mul,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,startAt,Nat.mod_mod] at t
    exact False.elim (g t)
  exfalso
  have eq := param p (span q) c.1
  have t := lookup e (Nat.mod_lt (p/span q) (Nat.pos_of_ne_zero n))
  simp only [read,excluded,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at t
  rcases t with (⟨u,v⟩|⟨u,v⟩)|⟨⟨u,v⟩,hit⟩
  · have dp := (eq.dvd_iff (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero u)
        (span q))).mpr (Nat.dvd_of_mod_eq_zero v)
    have np := hp.out.eq_one_or_self_of_dvd _ dp
    omega
  · have dp := ((eq.add_right 1).dvd_iff (Nat.dvd_of_mod_eq_zero u)).mpr (Nat.dvd_of_mod_eq_zero v)
    exact ok (Nat.dvd_iff_mod_eq_zero.mp dp)
  · let k := c.2 / (256^(p/span q%c.1)) % 256
    let b := p%span q+span q*(p/span q%c.1)
    have dk : k ∣ c.1 := Nat.dvd_of_mod_eq_zero v
    have hk : k.Coprime p := Nat.Coprime.of_dvd_left (dk.trans (Nat.dvd_of_mod_eq_zero m)) cp
    have eq' : p ≡ b [MOD k*span q] := eq.of_dvd (by
      rw [mul_comm k];exact mul_dvd_mul_left _ dk)
    have z := cast_cut (d:=d.val) nl' s b k
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
      cut_reduced lt large nl hl h (Nat.pos_of_ne_zero u) hk eq',
      zero_mul,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,cutAt,Nat.mod_mod] at z
    exact hit z

include lt large ok cp in
theorem target {R : Type*} [Field R] [Algebra (ZMod q) R]
    {w : R} (hw : IsPrimitiveRoot w p)
    (ne : p%q ≠ 1) {c : ℕ → ℕ → ℕ × ℕ}
    (tab : batch q B (p%span q) c = true)
    (l d : ZMod q) : Target R p l d := by
  have np : (p:ZMod q) ≠ 1 := fun e => ne (by rw [←ZMod.val_natCast,e,ZMod.val_one])
  apply reduction hw lt large d np l
  intro nl hl h
  have u : 2≤l.val := by
    have t := ZMod.val_pos.mpr nl
    have r : l.val≠1 := fun e => hl (ZMod.val_injective q (by rw [e,ZMod.val_one]))
    omega
  have small : l.val-2<q-2 := by have := l.val_lt; omega
  rw [batch] at tab
  have t := lookup tab small
  have z := lookup t d.val_lt
  rw [Nat.sub_add_cancel u] at z
  exact sound lt large ok cp nl hl h z

#print axioms sound
#print axioms target

end Proofs.Beal.VariableOrbitOddMomentFinite
