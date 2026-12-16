module

public import Proofs.Beal.VariableOrbitRayFourier
public import Proofs.Beal.VariableOrbitRayReduced
import Mathlib.Tactic

/-! # Fourier inversion on the multiplicative monoid algebra -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayInjective
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
open VariableOrbitRayFourier
open VariableOrbitRayReduced (table)
open MonoidAlgebra
variable {w : ZMod q} (hw : IsPrimitiveRoot w p)

def fourier (t : Q) (b : P) : MonoidAlgebra Q P →+ Q where
  toFun f := ∑ x : P, f.coeff x * phase t (b*x)
  map_zero' := by simp
  map_add' f g := by simp [add_mul,sum_add_distrib]

theorem at_single (t : Q) (b x : P) (v : Q) :
    fourier t b (single x v) = v*phase t (b*x) := by
  simp [fourier,coeff_single,Finsupp.single_apply,ite_mul]

theorem square (t : Q) (b : P) (f : P → Q) :
    fourier t b (table f * table f) =
      ∑ i : P, f i * ∑ j : P, f j * phase t ((b*i)*j) := by
  simp only [table,sum_mul,mul_sum,single_mul_single,map_sum,at_single,mul_assoc]
  rw [sum_comm]

include hw in
theorem orthogonal (z : P) : (∑ b : P, phase w (b*z)) = if z=0 then (p:Q) else 0 := by
  by_cases hz : z=0
  · simp [hz,phase,ZMod.card]
  · rw [ite_eq_right hz]
    simp only [mul_comm _ z,VariableOrbitRayFourier.mul hw.pow_eq_one z]
    exact (to_range (p:=p) (fun i => phase w z ^ i)).trans (vanish (primitive hw hz))

include hw in
theorem inversion (f : MonoidAlgebra Q P) (a : P) :
    (∑ b : P, fourier w b f * phase w (b*(-a))) = f.coeff a * (p:Q) := by
  simp only [fourier,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sum_mul,mul_assoc,
    ←VariableOrbitRayFourier.add hw.pow_eq_one,←mul_add,←sub_eq_add_neg]
  rw [sum_comm]
  simp_rw [←mul_sum,orthogonal hw,sub_eq_zero]
  simp

include hw in
theorem injective (lt : p<q) (f : MonoidAlgebra Q P) (zero : ∀ b, fourier w b f=0) :
    f=0 := by
  have np : (p:Q) ≠ 0 := (ZMod.natCast_eq_zero_iff p q).not.mpr
    (fun d => (Nat.not_le.mpr lt) (Nat.le_of_dvd hp.out.pos d))
  apply MonoidAlgebra.ext
  ext a
  have e := inversion hw f a
  simp only [zero,zero_mul,sum_const_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right np

#print axioms inversion
#print axioms injective

end
end Proofs.Beal.VariableOrbitRayInjective
