module

public import Proofs.Beal.VariableOrbitRayOddTrace
import Mathlib.Tactic

/-! # Fourier inversion with prime-field coefficients and extension-field phases -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOddConvolution
open Finset MonoidAlgebra VariableOrbitRayOrbitSum
open VariableOrbitRayFourier (to_range)
open VariableOrbitRayReduced (table)
noncomputable section
set_option maxHeartbeats 1000000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q

theorem orthogonal (hw : IsPrimitiveRoot w p) (z : P) :
    (∑ b : P, phase w (b*z)) = if z=0 then (p:K) else 0 := by
  by_cases hz : z=0
  · simp [hz,phase,ZMod.card]
  · rw [ite_eq_right hz]
    simp only [mul_comm _ z,mul hw.pow_eq_one z]
    exact (to_range (p:=p) (fun i => phase w z ^ i)).trans (vanish (primitive hw hz))

variable [Algebra (ZMod q) K]
local notation "ι" => algebraMap (ZMod q) K

def fourier (w : K) (b : P) : MonoidAlgebra Q P →+ K where
  toFun f := ∑ x : P, ι (f.coeff x) * phase w (b*x)
  map_zero' := by simp
  map_add' f g := by simp [add_mul,sum_add_distrib]

theorem at_single (w : K) (b x : P) (v : Q) :
    fourier w b (single x v) = ι v*phase w (b*x) := by
  simp [fourier,coeff_single,Finsupp.single_apply,ite_mul,apply_ite]

theorem square (w : K) (b : P) (f : P → Q) :
    fourier w b (table f * table f) =
      ∑ i : P, ι (f i) * ∑ j : P, ι (f j) * phase w ((b*i)*j) := by
  simp only [table,sum_mul,mul_sum,single_mul_single,map_sum,at_single,map_mul,mul_assoc]
  rw [sum_comm]

theorem inversion (hw : IsPrimitiveRoot w p) (f : MonoidAlgebra Q P) (a : P) :
    (∑ b : P, fourier w b f * phase w (b*(-a))) = ι (f.coeff a) * (p:K) := by
  simp only [fourier,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sum_mul,mul_assoc,
    ←add hw.pow_eq_one,←mul_add,←sub_eq_add_neg]
  rw [sum_comm]
  simp_rw [←mul_sum,orthogonal hw,sub_eq_zero]
  simp

theorem injective (hw : IsPrimitiveRoot w p) (lt : p<q) (f : MonoidAlgebra Q P)
    (zero : ∀ b, fourier w b f=0) : f=0 := by
  have np : (p:Q) ≠ 0 := (ZMod.natCast_eq_zero_iff p q).not.mpr
    (fun d => (Nat.not_le.mpr lt) (Nat.le_of_dvd hp.out.pos d))
  have n : (p:K) ≠ 0 := by
    rw [←map_natCast ι]
    exact (map_ne_zero_iff _ (algebraMap Q K).injective).mpr np
  apply MonoidAlgebra.ext
  ext a
  have e := inversion hw f a
  simp only [zero,zero_mul,sum_const_zero] at e
  exact (map_eq_zero_iff _ (algebraMap Q K).injective).mp
    ((mul_eq_zero.mp e.symm).resolve_right n)

theorem vanishing (hw : IsPrimitiveRoot w p) (lt : p<q) (f : P → Q)
    (zero : ∀ b, ∑ i : P, ι (f i)*∑ j : P, ι (f j)*phase w ((b*i)*j)=0) :
    f 1 = 0 := by
  apply VariableOrbitRayReduced.reduced lt f _ 1
  apply injective hw lt
  intro b
  rw [square,zero]

#print axioms square
#print axioms injective
#print axioms vanishing
end
end Proofs.Beal.VariableOrbitRayOddConvolution
