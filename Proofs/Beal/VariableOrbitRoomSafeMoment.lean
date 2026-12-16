module

public import Proofs.Beal.VariableOrbitRoomSafeWeight
import Mathlib.Tactic

/-! # An odd moment is nonzero over every extension under the base certificate -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeMoment
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableAwayFields (Range exponent residue_square)
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitCMKernel (kernel x delta)
open VariableOrbitCompositeProjection (pair spec)
open VariableOrbitCMLineQuadratic (lift)
open VariableOrbitCMWeightIndex (right right_neg)
open VariableWitt (W ρ)
open scoped Classical
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)
    {K : Type*} [Field K] [CharP K q]
local notation "N" => (p*q)
local notation "U" => (ZMod (p*q))ˣ
local notation "P" => (ZMod p)ˣ
local notation "Q" => (ZMod q)ˣ
local notation "D" => DirichletCharacter (W q K) N
local notation "ι" => ZMod.castHom (dvd_refl q) K
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000

open VariableOrbitProgressionConvolution (R M coeff_M convolution)
open VariableOrbitBernoulliFinite (row)
variable (φ : (ZMod p)ˣ →* K)

def moment (f : R p q) := ∑ a : P, ι (f.coeff a) * φ a

theorem product (f g : R p q) : moment φ (f*g) = moment φ f * moment φ g := by
  simp only [moment,VariableOrbitProgressionConvolution.convolution,map_sum,map_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft i⁻¹)
  intro j
  change ι (f.coeff i) * ι (g.coeff (i⁻¹*j)) * φ j =
    ι (f.coeff i) * φ i * (ι (g.coeff (i⁻¹*j)) * φ (i⁻¹*j))
  rw [show φ j=φ i*φ (i⁻¹*j) by rw [←map_mul,mul_inv_cancel_left]]
  ring

theorem two (oq : Odd q) : (2:K) ≠ 0 := by
  rw [← Nat.cast_ofNat, Ne, CharP.cast_eq_zero_iff K q]
  intro dv
  exact hq.out.ne_one (Nat.eq_one_of_dvd_coprimes oq.coprime_two_right (dvd_refl q) dv)

theorem nonzero (a : Preliminary p q) (neg : φ (-1) = -1) :
    (∑ u : P, (u.val.val:K) * φ u) ≠ 0 := by
  have target : moment φ (M p q) = 2 := by
    simp only [moment,coeff_M,map_sub,sub_mul,sum_sub_distrib]
    simp [apply_ite,ite_mul,neg]
    ring
  intro z
  have vanish : moment φ (row p q 1) = 0 := by
    simp only [moment,VariableOrbitBernoulliFinite.one,map_div₀,map_natCast]
    simp only [div_eq_inv_mul,mul_assoc,←mul_sum,z,mul_zero]
  obtain ⟨g,e⟩ := (VariableOrbitRankArithmetic.base_iff a.h.ne.symm a.odd).mp a.base
  apply two (K:=K) a.odd
  rw [←target,e,product,vanish,zero_mul]

#print axioms product
#print axioms two
#print axioms nonzero

end
end Proofs.Beal.VariableOrbitRoomSafeMoment
