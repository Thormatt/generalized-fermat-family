module

public import Proofs.Beal.VariableOrbitRayShiftDigit
import Mathlib.Tactic

/-! # All branch shifts in the doubling orbit

For d(w)=D(1−[w]), the axis shift is d(w²)−d(w). Each infinity
shift is d(w²)−2d(w) plus a prime-field constant.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftDouble
open VariableWitt VariableCharacter VariableCusp VariableSplitWitt
open VariableOrbitRayShiftDigit
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

variable {q : ℕ} [hq : Fact q.Prime] {K : Type*} [Field K] [CharP K q] [Finite K]
local notation "π" => ρ q K
local notation "Z" => liftRoot q

def d (q : ℕ) [Fact q.Prime] [CharP K q] (w : K) := D (liftRoot q (1:K) - liftRoot q w)

theorem d_eq (w : K) : d q w = D (1-Z w) := by rw [d,liftRoot,map_one]

theorem d_frob (w : K) (n : ℕ) : d q (w^(q^n)) = d q w ^ (q^n) := by
  rw [d_eq,d_eq,←iterate,map_sub,map_one,liftRoot,liftRoot,WittVector.map_teichmuller]
  rfl

variable {p : ℕ} [hp : Fact p.Prime] {w : K} (h : VariableAwayFields.Range p q)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)

omit [CharP K q] [Finite K] in
include hw in
theorem minus_unit : π (1-Z w) ≠ 0 := by
  rw [map_sub,map_one,residue_liftRoot]
  exact sub_ne_zero.mpr (hw.ne_one hp.out.one_lt).symm

omit [CharP K q] [Finite K] hp in
include h hw in
theorem plus_unit : π (1+Z w) ≠ 0 := by
  rw [map_add,map_one,residue_liftRoot]
  intro e
  have neg : w = -1 := eq_neg_of_add_eq_zero_right e
  exact h.odd.not_ge (Nat.le_of_dvd (by decide) (hw.dvd_of_pow_eq_one 2
    (by rw [neg,neg_one_sq])))

include hw odd in
theorem d_inv : d q w⁻¹ = d q w := by
  have inv := hw.inv
  have n : π (-1)≠0 := by rw [map_neg,map_one]; exact neg_ne_zero.mpr one_ne_zero
  have z : π (Z w) ≠ 0 := by rw [residue_liftRoot]; exact hw.ne_zero hp.out.ne_zero
  have a : π (-1*Z w) ≠ 0 := by rw [map_mul];exact mul_ne_zero n z
  have rel : -1*Z w*(1-Z w⁻¹)=1-Z w := by
    have hu : Z w * Z w⁻¹=1 := by
      rw [liftRoot,liftRoot,←map_mul,mul_inv_cancel₀ (hw.ne_zero hp.out.ne_zero),map_one]
    rw [mul_sub,mul_one,mul_assoc,hu]
    ring
  rw [d_eq,d_eq,←rel,product a (minus_unit inv),product n z,minus odd,root,zero_add,zero_add]

include h hw in
theorem plus : D (1+Z w)=d q (w^2)-d q w := by
  rw [d_eq,d_eq,liftRoot_pow,show 1-Z w^2=(1+Z w)*(1-Z w) by ring,
    product (plus_unit h hw) (minus_unit hw),add_sub_cancel_right]

omit [Finite K] in
include odd in
theorem two_ne : π (2:W q K) ≠ 0 := by
  rw [map_ofNat]
  obtain ⟨n,e⟩ := odd
  exact residue_two_ne e.symm

omit [Finite K] in
include h in
theorem p_ne : π (p:W q K) ≠ 0 := by
  rw [map_natCast,Ne,CharP.cast_eq_zero_iff K q,Nat.dvd_prime hp.out]
  exact not_or.mpr ⟨hq.out.ne_one,h.ne⟩

variable (br : Branch)

private theorem base :
    shift q (π (disk h br odd hw).E) = D (2:W q K) +
      D (VariableWittDisk.num p q br (Z w)) - D (VariableWittDisk.den q br (Z w)) := by
  have dn : π (VariableWittDisk.den q br (Z w))≠0 :=
    ((VariableWittDisk.den_unit odd hw br).map π).ne_zero
  have eq := product (disk h br odd hw).nonzero dn
  change D (VariableWittDisk.gamma p q br w * _) = _ at eq
  rw [VariableWittDisk.gamma_spec odd hw br] at eq
  rw [shift_eq,eq]
  ring

theorem axis :
    shift q (π (disk h .axis odd hw).E) = d q (w^2)-d q w := by
  have em := minus_unit (q:=q) hw
  have ep := plus_unit h hw
  have ef : π (-1*(1-Z w)^2) ≠ 0 := by
    rw [map_mul,map_pow,map_neg,map_one]
    exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ em)
  have ez : π (Z w) ≠ 0 := by rw [residue_liftRoot]; exact hw.ne_zero hp.out.ne_zero
  have sc : ((((q-1)/2+1:ℕ):K)*2)=1 := by
    have e : ((q-1)/2+1)*2=q+1 := by obtain ⟨j,e⟩ := odd; omega
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,CharP.cast_eq_zero K q,
      zero_add] using congrArg (Nat.cast : ℕ→K) e
  let n := (q-1)/2+1
  have zn : π (2*Z w^n) ≠ 0 := by
    rw [map_mul,map_pow]
    exact mul_ne_zero (two_ne odd) (pow_ne_zero _ ez)
  have pu : π ((-1*(1-Z w)^2)^n) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ef
  rw [base]
  change D (2:W q K) + D ((-(1-Z w)^2)^n*(1+Z w))- D (2*Z w^n*(1-Z w))=_
  rw [←neg_one_mul ((1-Z w)^2),product pu ep,product zn em,product (two_ne odd)
    (by rw [map_pow];exact pow_ne_zero _ ez),power ez,root, power ef,
    product (by rw [map_neg,map_one]; exact neg_ne_zero.mpr one_ne_zero) (by rw [map_pow];exact pow_ne_zero _ em),minus odd,power em,
    Nat.cast_ofNat,plus h hw,←d_eq]
  change (n:K)*2=1 at sc
  linear_combination d q w * sc

def constant (p q : ℕ) (br : Branch) : ℤ :=
  match br with
  | .axis => 0
  | .unramified => VariableRealUnit.scale p q
  | .ramified => -1

theorem infinity (off : br ≠ .axis) :
    shift q (π (disk h br odd hw).E) =
      d q (w^2)-2*d q w + (constant p q br:K)*D (p:W q K) := by
  have em := minus_unit (q:=q) hw
  have ep := plus_unit h hw
  have et : π (2:W q K) ≠ 0 := two_ne odd
  have ec : π (p:W q K) ≠ 0 := p_ne h
  rw [base]
  cases br with
  | axis => exact (off rfl).elim
  | unramified =>
    simp only [VariableWittDisk.num,VariableWittDisk.den,constant,Int.cast_natCast]
    rw [product (by rw [map_pow];exact pow_ne_zero _ ec) ep,power ec,product et em,
      plus h hw,←d_eq]
    ring
  | ramified =>
    have et' : π ((2:W q K)^(q-1)) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ et
    have ec' : π ((p:W q K)^(q-1)) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ec
    simp only [VariableWittDisk.num,VariableWittDisk.den,one_mul,constant,Int.cast_neg,Int.cast_one]
    rw [product (by rw [map_mul];exact mul_ne_zero et' ec') ep,
      product et' ec',power ec,power et,plus h hw,←d_eq,Nat.cast_sub hq.out.one_le,
      CharP.cast_eq_zero K q,Nat.cast_one]
    ring

#print axioms d_frob
#print axioms d_inv
#print axioms axis
#print axioms infinity
end
end Proofs.Beal.VariableOrbitRayShiftDouble
