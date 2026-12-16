module

public import Proofs.Beal.VariableOrbitProgressionConvolution
public import Proofs.Beal.VariableOrbitJacobiLinear
import Mathlib.Tactic

/-! # The ordinary Jacobi table is divisibility of the odd projector -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionBase
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open MonoidAlgebra VariableOrbitProgressionConvolution
open VariableOrbitJacobiLinear (Certificate)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "F" => ZMod q
local notation "U" => (ZMod p)ˣ

/-- The table is read at the inverse coordinate. -/
def read (p q : ℕ) [Fact p.Prime] (L : ℕ → ℕ) : R p q :=
  pack fun j => (L ((j⁻¹:(ZMod p)ˣ):ZMod p).val : ZMod q)

def write (f : R p q) (n : ℕ) : ℕ :=
  if h : (n:ZMod p) ≠ 0 then (f.coeff (Units.mk0 (n:ZMod p) h)⁻¹).val else 0

theorem read_write (f : R p q) : read p q (write f)=f := by
  apply MonoidAlgebra.ext
  ext j
  rw [read,coeff_pack,write,ZMod.natCast_zmod_val,dite_eq_left (Units.ne_zero _),
    Units.mk0_val,inv_inv,ZMod.natCast_zmod_val]

theorem output (f : R p q) (L : ℕ → ℕ) (j : U) :
    (f*read p q L).coeff j⁻¹ = ∑ i : U, f.coeff i * (L ((j*i:U):ZMod p).val:F) := by
  simp only [convolution,read,coeff_pack,mul_inv_rev,inv_inv]

theorem target (j : U) :
    (M p q).coeff j⁻¹=(if j=1 then 1 else 0)-(if j= -1 then 1 else 0) := by
  have e : j⁻¹= -1 ↔ j= -1 := by rw [inv_eq_iff_eq_inv,inv_neg,inv_one]
  simp only [coeff_M,e,inv_eq_one]

def raw (p q : ℕ) [Fact p.Prime] : R p q := pack fun i => ((i:ZMod p).val:ZMod q)

theorem table (L : ℕ → ℕ) :
    Certificate q (-1:U) L ↔ raw p q * read p q L = -(M p q + M p q) := by
  have e (j : U) :
      (raw p q * read p q L).coeff j⁻¹ = (-(M p q+M p q)).coeff j⁻¹ ↔
      ((∑ i : U, (i:ZMod p).val * L ((j*i:U):ZMod p).val) + (if j=1 then 1 else 0) +
      (if j= -(-1:U) then 1 else 0)) ≡
      ((if j= -1 then 1 else 0) + (if j= -1 then 1 else 0)) [MOD q] := by
    simp only [output,raw,coeff_pack,coeff_neg,coeff_add,Finsupp.neg_apply,
      Finsupp.add_apply,target,←ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_sum,
      Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,neg_neg]
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro t
    apply MonoidAlgebra.ext
    ext j
    simpa only [inv_inv] using (e j⁻¹).mpr (t j⁻¹)
  · intro t j
    exact (e j).mp (by rw [t])

omit hp in
theorem twice : M p q * M p q=M p q+M p q := by
  unfold M
  linear_combination z_sq p q

theorem contrast (cls : (p:F)= -1) : M p q * raw p q = A p q := by
  apply MonoidAlgebra.ext
  ext i
  let _ : NeZero (i:ZMod p) := ⟨i.ne_zero⟩
  rw [M,sub_mul,one_mul,z,coeff_sub,Finsupp.sub_apply,coeff_single_mul_apply,inv_neg,inv_one,
    neg_one_mul,one_mul,raw,A,coeff_pack,coeff_pack,coeff_pack,Units.val_neg,
    ZMod.val_neg_of_ne_zero _,Nat.cast_sub (i:ZMod p).val_lt.le,cls]
  ring

theorem criterion (cls : (p:F)= -1) (odd : Odd q) :
    (∃ L, Certificate q (-1:U) L) ↔ A p q ∣ M p q := by
  constructor
  · rintro ⟨L,ht⟩
    have two := two_unit p odd
    apply (two.dvd_mul_right).mp
    apply (two.dvd_mul_right).mp
    refine ⟨-read p q L,?_⟩
    rw [mul_neg,←contrast cls,mul_assoc _ (raw p q),(table L).mp ht,mul_neg,mul_add,twice]
    ring
  · rintro ⟨f,eq⟩
    refine ⟨write (-(M p q*f+M p q*f)),(table _).mpr ?_⟩
    rw [read_write,mul_neg,mul_add,←mul_assoc,mul_comm (raw p q),contrast cls,←eq]

#print axioms read_write
#print axioms table
#print axioms criterion

end
end Proofs.Beal.VariableOrbitProgressionBase
