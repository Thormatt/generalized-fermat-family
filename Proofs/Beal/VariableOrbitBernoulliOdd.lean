module

public import Proofs.Beal.VariableOrbitBernoulliLinear
public import Proofs.Beal.VariableOrbitGroupCoprime
import Mathlib.Tactic

/-! # Detect minus divisibility on the degree half support -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliOdd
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

/- A cyclic projection may be tested just on its polynomial support. -/
include hg in
theorem project (E W : F[X]) (cop : IsCoprime E W) (dv : W∣X^(p-1)-1)
    (ann : ev g W * ev g E=0) (a : R p q) :
    a ∣ ev g E ↔ IsCoprime (VariableOrbitGroupPolynomial.repr (p-1) g a) W := by
  let H := VariableOrbitGroupPolynomial.repr (p-1) g a
  have he : ev g H = a := ev_repr hg (ZMod.card_units p) a
  constructor
  · rintro ⟨k,eq⟩
    let K := VariableOrbitGroupPolynomial.repr (p-1) g k
    have slot : ev g (E-H*K)=0 := by
      have hk : ev g K=k := ev_repr hg (ZMod.card_units p) k
      rw [map_sub,map_mul,he,hk,eq,sub_self]
    have d := dv.trans ((VariableOrbitGroupKernel.kernel hg
      (Nat.sub_pos_of_lt hp.out.one_lt) _).mp slot)
    obtain ⟨t,ht⟩ := d
    obtain ⟨u,v,w⟩ := cop
    change IsCoprime H W
    refine ⟨u*K,v+u*t,?_⟩
    linear_combination w-u*ht
  rintro ⟨u,v,w⟩
  change u*H+v*W=1 at w
  have eq := congrArg (ev g) w
  rw [map_add,map_mul,map_mul,he,map_one] at eq
  refine ⟨ev g u*ev g E,?_⟩
  linear_combination -(ev g E)*eq+(ev g v)*ann

include large

theorem half : p-1=(p-1)/2*2 := by
  obtain ⟨k,e⟩ := hp.out.odd_of_ne_two large.ne'
  omega

include hg in
theorem flip : ev (R:=F) g (X^((p-1)/2))=z p q := by
  have gen : IsPrimitiveRoot (g:ZMod p) (p-1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
  have ne := (IsPrimitiveRoot.pow (Nat.sub_pos_of_lt hp.out.one_lt) gen
    (half large)).eq_neg_one_of_two_right
  have eq : g^((p-1)/2)= -1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,ne,Units.val_neg,Units.val_one]
  rw [map_pow,VariableOrbitGroupPolynomial.ev_X,←map_pow,eq,MonoidAlgebra.of_apply,z]

theorem factor : (X^(p-1)-1 : F[X]) = (X^((p-1)/2)+1)*(X^((p-1)/2)-1) := by
  conv_lhs => rw [half large,pow_mul]
  ring

omit large in
include odd in
theorem unit : IsUnit (2:F[X]) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne odd)).map (C (R:=F))

include hg odd in
theorem criterion (a : R p q) :
    a ∣ M p q ↔ IsCoprime (VariableOrbitGroupPolynomial.repr (p-1) g a) (X^((p-1)/2)+1) := by
  have cop : IsCoprime (1-X^((p-1)/2) : F[X]) (X^((p-1)/2)+1) := by
    obtain ⟨u,hu⟩ := isUnit_iff_dvd_one.mp (unit odd)
    refine ⟨u,u,?_⟩
    linear_combination -hu
  have dv : X^((p-1)/2)+1 ∣ (X^(p-1)-1 : F[X]) := by rw [factor large]; exact dvd_mul_right _ _
  have ann : ev (R:=F) g (X^((p-1)/2)+1)*ev g (1-X^((p-1)/2))=0 := by
    rw [map_add,map_sub,map_one,flip large hg]
    linear_combination -VariableOrbitProgressionConvolution.z_sq p q
  have e := project hg _ _ cop dv ann a
  rwa [map_sub,map_one,flip large hg,←M] at e

#print axioms project
#print axioms flip
#print axioms criterion

end
end Proofs.Beal.VariableOrbitBernoulliOdd
