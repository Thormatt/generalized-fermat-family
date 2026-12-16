module

public import Proofs.Beal.VariableOrbitOddMoment
import Mathlib.Tactic

/-! # Fourier extraction of a single moment from the Jacobi identity -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentPower
open Finset VariableOrbitOddMoment
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {R : Type*} [Field R] [Algebra (ZMod q) R]
    {w : R} (hw : IsPrimitiveRoot w p)
local notation "ι" => algebraMap (ZMod q) R
local notation "U" => (ZMod p)ˣ

def moment (p : ℕ) (F : ℕ → ZMod q) (k : ℕ) : ZMod q :=
  ∑ n ∈ Ico 1 p, (↑(k*n%p):ZMod q)*F n

def Test (p : ℕ) (F : ℕ → ZMod q) : Prop :=
  ∀ k : ℕ, k.Coprime p → moment p F k = 0

theorem co {n : ℕ} (hn : n ∈ Ico 1 p) : n.Coprime p :=
  (hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hn).1 (mem_Ico.mp hn).2)).symm

include hw

theorem character (x : ZMod p) :
    ∑ i ∈ range p, (w^x.val)^i = if x=0 then (p:R) else 0 := by
  split
  · subst x
    simp
  · rename_i h
    exact (hw.pow_of_coprime _ (co (mem_Ico.mpr ⟨ZMod.val_pos.mpr h,x.val_lt⟩))).geom_sum_eq_zero
      hp.out.one_lt

theorem times (x : ZMod p) (n : ℕ) : (w^x.val)^n = w^(x*n).val := by
  rw [←pow_mul,←pow_mod_orderOf w (x.val*n),←hw.eq_orderOf,ZMod.val_mul,
    ZMod.val_natCast,Nat.mul_mod_mod]

theorem shift (x y : ZMod p) : w^x.val*w^y.val = w^(x+y).val := by
  rw [←pow_add,←pow_mod_orderOf w (x.val+y.val),←hw.eq_orderOf,ZMod.val_add]

theorem filter_one {n k : ℕ} (hn : n ∈ Ico 1 p) (hk : k.Coprime p) (i : U) :
    ∑ j ∈ range p,
      ((w^(-(↑((ZMod.unitOfCoprime k hk)⁻¹):ZMod p)).val)^j - 1) *
      (((w^j)^((↑i⁻¹:ZMod p).val))^n) =
      if i=ZMod.unitOfCoprime (k*n) (hk.mul_left (co hn)) then (p:R) else 0 := by
  let a := ZMod.unitOfCoprime k hk
  let b := ZMod.unitOfCoprime n (co hn)
  have eq (j : ℕ) : ((w^j)^((↑i⁻¹:ZMod p).val))^n =
      (w^((↑(i⁻¹*b):ZMod p).val))^j := by
    rw [pow_right_comm w j, pow_right_comm _ j n, times hw]
    rfl
  have ij : -(↑a⁻¹:ZMod p)+(↑(i⁻¹*b):ZMod p)=0 ↔
      i=ZMod.unitOfCoprime (k*n) (hk.mul_left (co hn)) := by
    have ab : ZMod.unitOfCoprime (k*n) (hk.mul_left (co hn)) = a*b :=
      Units.ext (by simp [a,b])
    rw [neg_add_eq_zero,Units.val_inj,ab,inv_eq_iff_eq_inv, mul_inv_rev,inv_inv,
      eq_comm,inv_mul_eq_iff_eq_mul,mul_comm b]
  simp_rw [eq,sub_mul,one_mul,←mul_pow,shift hw]
  rw [sum_sub_distrib,character hw,character hw,ite_eq_right (Units.ne_zero _),sub_zero]
  exact if_congr ij rfl rfl

theorem test (lt : q<p) {F : ℕ → ZMod q} (power : Power R p F) :
    Test p F := by
  intro k hk
  let A (j : ℕ) := ((w^(-(↑((ZMod.unitOfCoprime k hk)⁻¹):ZMod p)).val)^j - 1)
  have h : ∑ j ∈ range p, A j * (∑ i : U, ((i:ZMod p).val:R) *
      poly p F ((w^j)^((↑i⁻¹:ZMod p).val))) = 0 := by
    apply sum_eq_zero
    intro j hj
    by_cases n : j=0
    · rw [show A j=0 from by simp only [A,n,pow_zero,sub_self],zero_mul]
    rw [power _ (hw.pow_of_coprime j (co (mem_Ico.mpr ⟨Nat.pos_of_ne_zero n,mem_range.mp hj⟩))),
      mul_zero]
  have e (i : U) (n : ℕ) (j : ℕ) :
      A j * (((i:ZMod p).val:R) * (ι (F n) * ((w^j)^((↑i⁻¹:ZMod p).val))^n)) =
      ((i:ZMod p).val:R) * ι (F n) * (A j * ((w^j)^((↑i⁻¹:ZMod p).val))^n) := by ring
  have nz : (p:R) ≠ 0 := by
    rw [←map_natCast ι,_root_.map_ne_zero,Ne,ZMod.natCast_eq_zero_iff]
    exact (Nat.prime_dvd_prime_iff_eq hq.out hp.out).not.mpr lt.ne
  apply (RingHom.injective ι)
  rw [map_zero]
  apply mul_right_cancel₀ nz
  rw [zero_mul,←h,moment,map_sum,sum_mul]
  simp only [poly,mul_sum,e]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro n hn
  simp_rw [←mul_sum,show ∀ i : U, ∑ j ∈ range p, A j * ((w^j)^((↑i⁻¹:ZMod p).val))^n =
    if i=ZMod.unitOfCoprime (k*n) (hk.mul_left (co hn)) then (p:R) else 0 from filter_one hw hn hk]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,ZMod.coe_unitOfCoprime,
    ZMod.val_natCast,map_mul,map_natCast]

#print axioms filter_one
#print axioms test

end
end Proofs.Beal.VariableOrbitOddMomentPower
