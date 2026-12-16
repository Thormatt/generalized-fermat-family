module

public import Proofs.Beal.VariableOrbitProgressionDigits
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic

/-! # Convolution and the character projections when p ≡ −1 modulo q

The constant projector has all entries equal to the inverse of −2.
The elements M and P are twice the projections onto the odd and the
nonconstant even subspaces respectively.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionConvolution
open Finset MonoidAlgebra
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 6800

abbrev R (p q : ℕ) := MonoidAlgebra (ZMod q) (ZMod p)ˣ
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q

def pack (f : U → F) : R p q := ⟨Finsupp.equivFunOnFinite.symm f⟩

section
variable (p q)

def A : R p q := pack fun i => 2*((i:ZMod p).val:F)+1
def B (t : ℕ) : R p q :=
  pack fun i => 2*∑ k ∈ Ico 1 ((i:ZMod p).val%q+1), (k:F)^(q-1-t)
def C : R p q := pack fun i => VariableOrbitProgressionDigits.C q (i:ZMod p)
def z : R p q := single (-1) 1
def T : R p q := pack fun _ => (-2:F)⁻¹
def M : R p q := 1-z p q
def P : R p q := 1+z p q-2*T p q

end

omit hq in
theorem coeff_pack (f : U → F) (i : U) : (pack f).coeff i = f i :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) i

theorem convolution (f g : R p q) (j : U) :
    (f*g).coeff j = ∑ i : U, f.coeff i * g.coeff (i⁻¹*j) := by
  rw [coeff_mul_apply_left,Finsupp.sum_fintype _ _ (by simp)]

theorem sum_T (f : R p q) (j : U) : (f*T p q).coeff j = (∑ i, f.coeff i)*(-2:F)⁻¹ := by
  simp only [convolution,T,coeff_pack,sum_mul]

theorem coeff_M (j : U) :
    (M p q).coeff j = (if j=1 then 1 else 0) - (if j= -1 then 1 else 0) := by
  simp only [M,z,one_def,coeff_sub,coeff_single,Finsupp.sub_apply,Finsupp.single_apply]
  simp only [eq_comm (a:=j)]

theorem coeff_P (j : U) :
    (P p q).coeff j =
      ((if j=1 then 1 else 0) + (if j= -1 then 1 else 0)) - 2*(-2:F)⁻¹ := by
  simp only [P,z,two_mul,one_def,coeff_sub,coeff_add,coeff_single,Finsupp.sub_apply,
    Finsupp.add_apply,Finsupp.single_apply,T,coeff_pack]
  simp only [eq_comm (a:=j)]

theorem two_ne (odd : Odd q) : (2:F) ≠ 0 := by
  have lt : 2<q := by obtain ⟨k,e⟩ := odd;have := hq.out.two_le; omega
  rw [←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) lt

theorem two_unit (p : ℕ) [Fact p.Prime] (odd : Odd q) : IsUnit (2 : R p q) := by
  simpa only [map_ofNat] using
    (isUnit_iff_ne_zero.mpr (two_ne odd)).map (algebraMap F (R p q))

theorem z_sq (p q : ℕ) [Fact q.Prime] : z p q*z p q=1 := by
  rw [z,single_mul_single,neg_mul_neg,one_mul,one_mul,one_def]

theorem z_T : z p q*T p q=T p q := by
  apply MonoidAlgebra.ext
  ext j
  rw [z,coeff_single_mul_apply,T,coeff_pack,coeff_pack,one_mul]

variable (large : q<p) (cls : (p:ZMod q) = -1) (odd : Odd q)
include cls

include odd in
theorem T_sq : T p q*T p q=T p q := by
  apply MonoidAlgebra.ext
  ext j
  rw [sum_T]
  simp only [T,coeff_pack,sum_const,card_univ,nsmul_eq_mul,ZMod.card_units]
  rw [Nat.cast_sub hp.out.one_le,Nat.cast_one,cls,show (-1:F)-1= -2 by ring,
    mul_inv_cancel₀ (neg_ne_zero.mpr (two_ne odd)),one_mul]

theorem z_A : z p q*A p q= -A p q := by
  apply MonoidAlgebra.ext
  ext j
  let _ : NeZero (j:ZMod p) := ⟨j.ne_zero⟩
  rw [z,coeff_single_mul_apply,inv_neg,inv_one,neg_one_mul,A,coeff_neg,
    Finsupp.neg_apply,coeff_pack,coeff_pack,one_mul,Units.val_neg,ZMod.val_neg_of_ne_zero,
    Nat.cast_sub (j:ZMod p).val_lt.le,cls]
  ring

include large odd in
theorem z_C : z p q*C p q=C p q := by
  apply MonoidAlgebra.ext
  ext j
  rw [z,coeff_single_mul_apply,inv_neg,inv_one,neg_one_mul,C,coeff_pack,coeff_pack,one_mul,
    Units.val_neg]
  exact VariableOrbitProgressionDigits.even large cls odd (j:ZMod p)

#print axioms convolution
#print axioms two_unit
#print axioms T_sq
#print axioms z_A
#print axioms z_C

end
end Proofs.Beal.VariableOrbitProgressionConvolution
