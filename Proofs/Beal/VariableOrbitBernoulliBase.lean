module

public import Proofs.Beal.VariableOrbitBernoulliFinite
import Mathlib.Tactic

/-! # The first Bernoulli row on the minus projection -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliBase
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset MonoidAlgebra
open VariableOrbitProgressionConvolution (R M z pack coeff_pack two_unit two_ne)
open VariableOrbitUniversalCut (label prime_ne)
open VariableOrbitUniversalRows (partialSum)
open VariableOrbitUniversalAlgebra (A B C P)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q
open VariableOrbitBernoulliFinite (row one)
open VariableOrbitProgressionProduct (project minus_square)

section
variable (p q)
def scale : R p q := single 1 (2*(p:ZMod q))
def offset : R p q := pack fun _ => (p:ZMod q)
end

theorem coeff (i : U) (f : R p q) :
    (scale p q * f).coeff i = 2*(p:F)*f.coeff i := by
  rw [scale,coeff_single_mul_apply,inv_one,one_mul]

theorem unit (ne : p≠q) (odd : Odd q) : IsUnit (scale p q) := by
  have a := mul_ne_zero (two_ne odd) (prime_ne ne)
  refine isUnit_iff_dvd_one.mpr ⟨single 1 (2*(p:ZMod q))⁻¹,?_⟩
  rw [scale,single_mul_single,one_mul,mul_inv_cancel₀ a,one_def]

theorem correction (ne : p≠q) : A p q = scale p q*row p q 1 - offset p q := by
  apply MonoidAlgebra.ext
  ext i
  rw [coeff_sub,Finsupp.sub_apply,coeff,VariableOrbitBernoulliFinite.one,A,coeff_pack,offset,coeff_pack]
  rw [mul_assoc,mul_div_cancel₀ _ (prime_ne ne)]

theorem constant : offset p q * M p q=0 := by
  have e : z p q * offset p q = offset p q := by
    apply MonoidAlgebra.ext
    ext i
    rw [z,coeff_single_mul_apply,offset,coeff_pack,coeff_pack,one_mul]
  rw [M,mul_sub,mul_one,mul_comm _ (z p q),e,sub_self]

theorem criterion (ne : p≠q) (odd : Odd q) :
    A p q ∣ M p q ↔ row p q 1 ∣ M p q := by
  have eq : A p q * M p q = scale p q*row p q 1 * M p q := by
    rw [correction ne,sub_mul,constant,sub_zero]
  have u := two_unit p odd
  have equiv : A p q ∣ M p q ↔ scale p q*row p q 1 ∣ M p q :=
    ⟨project u minus_square eq.symm,project u minus_square eq⟩
  rw [equiv]
  constructor
  · exact fun h => (dvd_mul_left _ _).trans h
  · intro h
    have res := mul_dvd_mul (show scale p q ∣ 1 from (unit ne odd).dvd) h
    rwa [one_mul] at res

#print axioms correction
#print axioms criterion

end
end Proofs.Beal.VariableOrbitBernoulliBase
