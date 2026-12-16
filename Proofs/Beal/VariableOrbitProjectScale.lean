module

public import Proofs.Beal.VariableOrbitProjectGeometric
public import Proofs.Beal.VariableOrbitProjectRelation
import Mathlib.Tactic

/-! # Verify the change of variables for the translated cyclotomic polynomial -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectScale
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitProjectRoots (G H factor)
open VariableOrbitProjectGeometric (curve)
open VariableOrbitProjectChart (Chart)

variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [IsDomain R]
  {g : ℕ} [hp : Fact (2*g+1).Prime] {ξ : R}

omit [CharZero k] [IsDomain R] in
theorem uniformizer (hξ : IsPrimitiveRoot ξ (2*g+1))
    (ι : R →+* k) (hi : Function.Injective ι) : ι (1-ξ)≠0 :=
  fun e => hξ.ne_one hp.out.one_lt (sub_eq_zero.mp (hi (e.trans (map_zero ι).symm))).symm

omit [CharZero k] in
theorem scaled (hξ : IsPrimitiveRoot ξ (2*g+1))
    (ι : R →+* k) (hi : Function.Injective ι) :
    C (ι (1-ξ))^(2*g+2) * curve ι ξ g = 1-(1+C (ι (1-ξ))*X)^(2*g+1) := by
  have e := congrArg (Polynomial.map ι) (factor hξ)
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,
    Polynomial.map_add,map_C,map_X] at e
  rw [curve,pow_succ,mul_assoc,←mul_assoc (C (ι (1-ξ))),←C_mul,mul_inv_cancel₀ (uniformizer hξ ι hi),C_1,one_mul,Polynomial.map_mul]
  exact e

theorem chart (hξ : IsPrimitiveRoot ξ (2*g+1))
    (ι : R →+* k) (hi : Function.Injective ι) {b : k} (hb : 4*b^(2*g+1) = -1) :
    Chart (2*g+1) (1/4) (b*ι (1-ξ)) (ι (1-ξ)^(g+1)/2) b (curve ι ξ g) := by
  have nz : b≠0 := by
    intro e
    rw [e,zero_pow (by omega : 2*g+1≠0),mul_zero] at hb
    exact (neg_ne_zero.mpr (one_ne_zero : (1:k)≠0)) hb.symm
  have hn := uniformizer hξ ι hi
  refine ⟨mul_ne_zero nz hn,div_ne_zero (pow_ne_zero _ hn) (by norm_num),?_⟩
  have y : (ι (1-ξ)^(g+1)/2)^2=(1/4: k)*ι (1-ξ)^(2*g+2) := by
    rw [div_pow,←pow_mul,show (g+1)*2=2*g+2 by omega]
    ring
  have x : C b + C (b*ι (1-ξ))*X=C b*(1+C (ι (1-ξ))*X) := by rw [C_mul];ring
  have e : b^(2*g+1)=-(1/4:k) := by linear_combination hb / 4
  rw [←C_pow,y,C_mul,C_pow,mul_assoc,scaled hξ ι hi,x,mul_pow,←C_pow,e,C_neg]
  ring

#print axioms scaled
#print axioms chart

end
end Proofs.Beal.VariableOrbitProjectScale
