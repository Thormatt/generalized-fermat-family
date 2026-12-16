module

public import Proofs.Beal.VariableOrbitSafeCorrelation
import Mathlib.Tactic

/-! # Projection tests in the index-two case -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeHalf
open Finset MonoidAlgebra VariableOrbitProgressionConvolution
open VariableOrbitSafeField VariableOrbitSafeParity VariableOrbitSafePair
open VariableOrbitSafeCorrelation
noncomputable section
set_option maxHeartbeats 1600000

variable {p q r u : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (ord : orderOf (q:ZMod r)=(r-1)/2)
    (cls : (p:ZMod q)= -1) (odd : Odd q)
    (uo : Odd u) (switch : (u:ZMod r)^((r-1)/2)= -1)
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q

def Varies (u : ℕ) (f : R p q) : Prop := ¬ Thin (corr u fun i => f.coeff i)

def auto (f : R p q) (k : U) : F := ∑ j : U, f.coeff j * f.coeff (k*j)

include safe in
omit hr in
theorem inverse (f : R p q) (h : ¬ Thin (auto f)) : Varies (2*r-1) f := by
  have e : corr (2*r-1) (fun i => f.coeff i) = auto f := by
    ext k
    apply sum_congr rfl
    intro j _
    have a : (j^(2*r-1))⁻¹ = j := by
      have a := hp.out.one_lt
      apply inv_eq_of_mul_eq_one_right
      rw [←pow_succ,show 2*r-1+1=2*r by omega,VariableOrbitSafeSimple.period safe]
    rw [a]
  rwa [Varies,e]

include safe ro ord odd uo switch

theorem small_character {K : Type} [Field K] (φ : R p q →+* K) (f : R p q)
    (zero : φ f=0) (symm : ∀ i : U, π φ (f.coeff (-i)) = χ φ (-1) * π φ (f.coeff i))
    (diff : Varies u f) : ∀ i : U, χ φ i ^ 2=1 := by
  let _ := VariableOrbitSafeField.field φ
  by_contra! big
  rw [expansion] at zero
  exact diff (thin safe ro ord odd uo switch (χ φ) (π φ)
    (fun i => f.coeff i) zero symm big)

theorem minus (f : R p q) (anti : z p q*f = -f)
    (diff : Varies u f) :
    f ∣ M p q ↔ signed r f ≠ 0 := by
  constructor
  · rintro ⟨g,e⟩ zero
    have a := target (q:=q) safe ro
    rw [e,product safe,zero,zero_mul] at a
    exact two_ne odd a.symm
  · intro nz
    have sq : M p q * M p q = 2 * M p q := by unfold M; linear_combination z_sq p q
    apply VariableOrbitSafeField.test sq
    intro K _ φ zero two
    have neg : χ φ (-1)= -1 := by
      rw [at_sign]
      rw [M,map_sub,map_one] at two
      linear_combination -two
    have symm : ∀ i : U, π φ (f.coeff (-i))=χ φ (-1)*π φ (f.coeff i) := by
      intro i
      have a := congrArg (fun g : R p q => g.coeff i) anti
      rw [z,coeff_single_mul_apply,inv_neg,inv_one,neg_one_mul,one_mul,
        coeff_neg,Finsupp.neg_apply] at a
      rw [a,map_neg,neg,neg_one_mul]
    have h := small_character safe ro ord odd uo switch φ f zero symm diff
    apply nz
    apply (π φ).injective
    rw [map_zero,←zero,expansion,signed,map_sum]
    apply sum_congr rfl
    intro i _
    rw [parity safe ro φ h i,neg]
    split <;> simp

include cls in
theorem plus (f : R p q) (plus : z p q*f = f)
    (diff : Varies u f) : f ∣ P p q := by
  have sq : P p q * P p q = 2 * P p q := by
    unfold P
    linear_combination z_sq p q - 4*z_T (p:=p) (q:=q) + 4*T_sq cls odd
  apply VariableOrbitSafeField.test sq
  intro K _ φ zero two
  have nz := ((two_unit p odd).map φ).ne_zero
  rw [map_ofNat] at nz
  have pos : χ φ (-1)= 1 := by
    have a : z p q*P p q=P p q := by
      unfold P
      linear_combination z_sq p q - 2*z_T (p:=p) (q:=q)
    have b := congrArg φ a
    rw [map_mul,two] at b
    rw [at_sign]
    exact mul_right_cancel₀ nz (b.trans (one_mul _).symm)
  have symm : ∀ i : U, π φ (f.coeff (-i))=χ φ (-1)*π φ (f.coeff i) := by
    intro i
    have a := congrArg (fun g : R p q => g.coeff i) plus
    rw [z,coeff_single_mul_apply,inv_neg,inv_one,neg_one_mul,one_mul] at a
    rw [a,pos,one_mul]
  have h := small_character safe ro ord odd uo switch φ f zero symm diff
  have trivial (i : U) : χ φ i=1 := by rw [parity safe ro φ h i,pos,ite_self]
  have ht : φ (T p q)=1 := by
    rw [expansion]
    simp only [T,coeff_pack,trivial,mul_one,←map_sum]
    rw [sum_const,card_univ,nsmul_eq_mul,ZMod.card_units,Nat.cast_sub hp.out.one_le,
      Nat.cast_one,cls,show (-1:F)-1= -2 by ring,
      mul_inv_cancel₀ (neg_ne_zero.mpr (two_ne odd)),map_one]
  rw [P,map_sub,map_add,map_one,map_mul,map_ofNat,←at_sign,pos,ht] at two
  exact nz (by linear_combination -two)

#print axioms inverse
#print axioms minus
#print axioms plus

end
end Proofs.Beal.VariableOrbitSafeHalf
