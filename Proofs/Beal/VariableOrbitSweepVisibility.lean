module

public import Proofs.Beal.VariableOrbitRayShiftScalar
import Mathlib.Tactic

/-! # Cyclic certificates for nonvanishing of all three Witt shifts

Each packed multiplier has radix q with constant coefficient first. Multiplying
by the corresponding cleared row gives 1−X modulo q and X^p−1. This certifies
all primitive roots at once, even when their degrees are small.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepVisibility
open Finset VariableCusp VariableSplitWitt
open VariableOrbitRayShiftBinomial VariableOrbitRayShiftScalar
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

structure Cert where
  axis : ℕ
  unramified : ℕ
  ramified : ℕ

def Cert.code (c : Cert) : Branch → ℕ
  | .axis => c.axis
  | .unramified => c.unramified
  | .ramified => c.ramified

def coeff (q i : ℕ) := q.factorial / (i.factorial * (q-i).factorial) / q

theorem coeff_eq {q i : ℕ} (hi : i≤q) : coeff q i=entry q i := by
  rw [coeff,entry,←Nat.choose_mul_factorial_mul_factorial hi,mul_assoc,
    Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))]

def weight (q : ℕ) (br : Branch) (i : ℕ) : ℤ :=
  if br = .axis then coeff q i else
    if i%2=0 then 2*(coeff q i:ℤ) else -2*(coeff q i:ℤ)

def exponent (q : ℕ) (br : Branch) (i : ℕ) : ℕ :=
  if br = .axis then i else if i%2=0 then i+q else i

def digit (q code j : ℕ) := code / q^j % q

def rotate (p q code j i : ℕ) := digit q code ((j+p-i%p)%p)

def sum1 (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => sum1 f n + f (n+1)

def output (p q : ℕ) (br : Branch) (code j : ℕ) : ℤ :=
  sum1 (fun i => weight q br i * rotate p q code j (exponent q br i)) (q-1)
    + scalar p q br * ((digit q code j : ℤ) - rotate p q code j (2*q))

def target (j : ℕ) : ℤ := (if j=0 then 1 else 0) - (if j=1 then 1 else 0)

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

def checkOne (p q : ℕ) (br : Branch) (code : ℕ) : Bool :=
  every (fun j => output p q br code j % q == target j % q) p

def check (p q : ℕ) (c : Cert) : Bool :=
  checkOne p q .axis c.axis && checkOne p q .unramified c.unramified &&
  checkOne p q .ramified c.ramified

theorem select {p q : ℕ} {c : Cert} (ok : check p q c) (br : Branch) :
    checkOne p q br (c.code br) := by
  simp only [check,Bool.and_eq_true] at ok
  cases br
  · exact ok.1.1
  · exact ok.1.2
  · exact ok.2

theorem each {f : ℕ → Bool} {n j : ℕ} (ok : every f n) (lt : j<n) : f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at ok
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with r|r
    · exact r.symm ▸ ok.1
    exact ih ok.2 r

theorem sum1_eq (f : ℕ → ℤ) (n : ℕ) : sum1 f n=∑ i ∈ Ico 1 (n+1), f i := by
  induction n with
  | zero => simp [sum1]
  | succ n ih =>
    rw [sum1,ih,sum_Ico_succ_top (by omega : 1≤n+1)]

noncomputable section
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] {w : K}

def cleared (p q : ℕ) (br : Branch) (w : K) : K :=
  (∑ i ∈ Ico 1 q, (weight q br i:K)*w^(exponent q br i)) + (scalar p q br:K)*(1-w^(2*q))

omit hp hq in
theorem axis (p q : ℕ) (w : K) : cleared p q .axis w=P q w := by
  simp only [cleared,weight,exponent,ite_true,VariableOrbitRayShiftScalar.scalar,VariableOrbitRayShiftScalar.factor,neg_zero,zero_mul,Int.cast_zero,
    add_zero,P,Int.cast_natCast]
  apply sum_congr rfl
  intro i hi
  rw [coeff_eq (mem_Ico.mp hi).2.le]

omit hp hq in
theorem other (p q : ℕ) (w : K) (br : Branch) (off : br ≠ .axis) :
    cleared p q br w=VariableOrbitRayShiftInfinity.F q (scalar p q br:K) w := by
  rw [cleared,VariableOrbitRayShiftInfinity.expand,VariableOrbitRayShiftFourier.value,
    VariableOrbitRayShiftFourier.value,←sum_add_distrib,pow_zero,←mul_sub]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [weight,exponent,ite_eq_right off,ite_eq_right off,coeff_eq (mem_Ico.mp hi).2.le,id_eq]
  by_cases ev : i%2=0
  · rw [ite_eq_left ev,ite_eq_left ev,(Nat.even_iff.mpr ev).neg_pow,one_pow,Int.cast_mul,
      Int.cast_ofNat,Int.cast_natCast]
    ring
  · have odd : Odd i := Nat.not_even_iff_odd.mp (fun e => ev (Nat.even_iff.mp e))
    rw [ite_eq_right ev,ite_eq_right ev,odd.neg_pow,one_pow,Int.cast_mul,Int.cast_neg,
      Int.cast_ofNat,Int.cast_natCast]
    ring

def atRoot (p : ℕ) [Fact p.Prime] (a : ℕ → K) (w : K) : K :=
  ∑ j : ZMod p, a j.val * w^j.val

omit hq in
theorem index (j : ZMod p) (i : ℕ) :
    (j - i).val=(j.val+p-i%p)%p := by
  rw [←ZMod.val_natCast,Nat.cast_sub (by have := Nat.mod_lt i hp.out.pos;omega),
    Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero,ZMod.natCast_mod]

omit hq in
theorem mono (hw : IsPrimitiveRoot w p) (a : ℕ → K) (i : ℕ) :
    atRoot p (fun j => a ((j+p-i%p)%p)) w=w^i*atRoot p a w := by
  rw [atRoot,atRoot,mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.addRight (i:ZMod p))
  intro j
  change w^i*(a j.val*w^j.val)=a (((j+i:ZMod p).val+p-i%p)%p)*w^(j+i:ZMod p).val
  have e : w^(j+i:ZMod p).val=w^(j.val+i) := by
    rw [pow_eq_pow_mod (j.val+i) hw.pow_eq_one,←ZMod.val_natCast,Nat.cast_add,
      ZMod.natCast_zmod_val]
  rw [←index,add_sub_cancel_right,e,pow_add]
  ring

omit hq in
theorem linear (a b : ℕ → K) (w : K) :
    atRoot p (fun j => a j+b j) w = atRoot p a w + atRoot p b w := by
  simp only [atRoot,add_mul,sum_add_distrib]

omit hq in
theorem scale (x : K) (a : ℕ → K) (w : K) :
    atRoot p (fun j => x*a j) w = x*atRoot p a w := by
  simp only [atRoot,mul_assoc,mul_sum]

omit hq in
theorem minus (a b : ℕ → K) (w : K) :
    atRoot p (fun j => a j-b j) w = atRoot p a w - atRoot p b w := by
  simp only [atRoot,sub_mul,sum_sub_distrib]

omit hq in
theorem total (a : ℕ → ℕ → K) (w : K) (q : ℕ) :
    atRoot p (fun j => ∑ i ∈ Ico 1 q, a i j) w =
    ∑ i ∈ Ico 1 q, atRoot p (a i) w := by
  simp only [atRoot,sum_mul]
  rw [sum_comm]

theorem product (hw : IsPrimitiveRoot w p) (br : Branch) (code : ℕ) :
    atRoot p (fun j => (output p q br code j:K)) w =
      cleared p q br w * atRoot p (fun j => (digit q code j:K)) w := by
  simp only [output,sum1_eq,Nat.sub_add_cancel hq.out.one_le,Int.cast_add,Int.cast_sum,
    Int.cast_mul,Int.cast_natCast,Int.cast_sub,rotate]
  rw [linear,total (fun i j => (weight q br i:K)*
     (digit q code ((j+p-exponent q br i % p)%p):K))]
  simp only [scale,minus]
  simp_rw [mono hw (fun j => (digit q code j:K))]
  rw [cleared,add_mul,sum_mul]
  simp only [mul_assoc,sub_mul,one_mul]

omit hq in
theorem answer (w : K) :
    atRoot p (fun j => (target j:K)) w = 1-w := by
  have l (j : ZMod p) : j.val=0 ↔ j=0 := ZMod.val_eq_zero j
  have r (j : ZMod p) : j.val=1 ↔ j=1 := ZMod.val_eq_one hp.out.one_lt j
  simp only [atRoot,target,l,r,Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_one,sub_mul,
    ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,ZMod.val_zero,
    ZMod.val_one,pow_zero,pow_one]

variable [CharP K q]

omit hp hq in
theorem residue {br : Branch} {code : ℕ} (ok : checkOne p q br code)
    (j : ℕ) (lt : j<p) : (output p q br code j:K)=(target j:K) := by
  have eq := beq_iff_eq.mp (each (f:=fun i => output p q br code i % q == target i % q) ok lt)
  rw [←sub_eq_zero,←Int.cast_sub,CharP.intCast_eq_zero_iff K q]
  exact Int.modEq_iff_dvd.mp (show target j ≡ output p q br code j [ZMOD (q:ℤ)] from eq.symm)

theorem good (hw : IsPrimitiveRoot w p) {br : Branch} {code : ℕ}
    (ok : checkOne p q br code) : cleared p q br w ≠ 0 := by
  have e := product (q:=q) hw br code
  have a : atRoot p (fun j => (output p q br code j:K)) w =
      atRoot p (fun j => (target j:K)) w := by
    apply sum_congr rfl
    intro i _
    exact congrArg (· * w^i.val) (residue ok i.val (ZMod.val_lt i))
  intro zero
  rw [a,answer,zero,zero_mul,sub_eq_zero] at e
  exact hw.ne_one hp.out.one_lt e.symm

theorem all [Finite K] (h : VariableAwayFields.Range p q) (odd : Odd q)
    (hw : IsPrimitiveRoot w p) (c : Cert) (ok : check p q c) (br : Branch) :
    Shift h br odd hw := by
  by_contra no
  apply good hw (select ok br)
  by_cases e : br=.axis
  · subst br
    rw [axis]
    exact (VariableOrbitRayShiftFold.axis_iff h odd hw).mp no
  rw [other p q w br e,scalar_eq h odd br]
  exact (VariableOrbitRayShiftInfinity.test h odd hw br e).mp no

#print axioms product
#print axioms good
#print axioms all

end
end Proofs.Beal.VariableOrbitSweepVisibility
