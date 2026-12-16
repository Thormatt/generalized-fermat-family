module

public import Proofs.Beal.VariableOrbitBernoulliOdd
import Mathlib.Tactic

/-! # The nonconstant even projection uses one geometric sum -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliEven
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial Finset
open VariableOrbitGroupPolynomial (ev repr ev_repr)
open VariableOrbitProgressionConvolution (R M z two_ne)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q
variable (large : 2<p) (odd : Odd q) {g : (ZMod p)ˣ} (hg : orderOf g=p-1)


open VariableOrbitBernoulliOdd (project half)
open VariableOrbitUniversalAlgebra (T P)
open VariableOrbitProgressionConvolution (pack coeff_pack)

def H (p q : ℕ) : (ZMod q)[X] := ∑ i ∈ range ((p-1)/2), X^i

def V (p q : ℕ) : (ZMod q)[X] := 1+X^((p-1)/2)

def E (p q : ℕ) [Fact q.Prime] : (ZMod q)[X] :=
  V p q - 2*(C ((p:ZMod q)-1)⁻¹*(H p q * V p q))

theorem step (p q : ℕ) : H p q * (X-1) = X^((p-1)/2)-1 := geom_sum_mul _ _

include large

theorem cycle : (∑ i ∈ range (p-1), (X:F[X])^i) = H p q*V p q := by
  have e : p-1 = (p-1)/2+(p-1)/2 := by have := half large;omega
  conv_lhs => rw [e,sum_range_add]
  simp only [H,V,pow_add,←mul_sum]
  ring

theorem divides : H p q ∣ (X^(p-1)-1) := by
  rw [VariableOrbitBernoulliOdd.factor large,←step]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

omit hp large in
include odd in
theorem coprime : IsCoprime (E p q) (H p q) := by
  obtain ⟨u,hu⟩ := isUnit_iff_dvd_one.mp (VariableOrbitBernoulliOdd.unit odd)
  refine ⟨u,u*(2*C ((p:F)-1)⁻¹*V p q-(X-1)),?_⟩
  rw [E,V]
  linear_combination -hu-u*step p q

include hg

theorem all (a : F) :
    ev g (C a*(H p q * V p q)) = (pack fun _ : U => a) := by
  rw [←cycle large,mul_sum]
  have e := ev_repr hg (ZMod.card_units p) (pack fun _ : U => a)
  simp only [VariableOrbitGroupPolynomial.repr,coeff_pack] at e
  exact e

theorem image : ev g (E p q) = P p q := by
  rw [E,map_sub,map_mul,map_ofNat,all large hg,V,map_add,map_one,
    VariableOrbitBernoulliOdd.flip large hg,P,T]

variable (cls : (p:ZMod q)≠1)
include cls

theorem annihilate : ev g (H p q)*ev g (E p q) = 0 := by
  let s := pack (fun _ : U => (1:F))
  have fix : s*T p q=s := by
    apply MonoidAlgebra.ext
    ext j
    rw [VariableOrbitUniversalAlgebra.sum_T]
    simp only [s,coeff_pack,sum_const,card_univ,nsmul_eq_mul,ZMod.card_units]
    rw [Nat.cast_sub hp.out.one_le,Nat.cast_one,mul_one,mul_inv_cancel₀ (sub_ne_zero.mpr cls)]
  have base : ev g (H p q)*(1+z p q)=s := by
    have t := all large hg (1:F)
    rw [C_1,one_mul,map_mul,V,map_add,map_one,VariableOrbitBernoulliOdd.flip large hg] at t
    exact t
  have e : P p q = (1+z p q)*(1-T p q) := by
    rw [P]
    linear_combination VariableOrbitUniversalAlgebra.z_T (p:=p) (q:=q)
  rw [image large hg,e,←mul_assoc,base,mul_sub,mul_one,fix,sub_self]

include odd in
theorem criterion (a : R p q) :
    a ∣ P p q ↔ IsCoprime (VariableOrbitGroupPolynomial.repr (p-1) g a) (H p q) := by
  have e := project hg _ _ (coprime (p:=p) odd) (divides large) (annihilate large hg cls) a
  rwa [image large hg] at e

#print axioms image
#print axioms annihilate
#print axioms criterion

end
end Proofs.Beal.VariableOrbitBernoulliEven
