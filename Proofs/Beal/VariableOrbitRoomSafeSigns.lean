module

public import Proofs.Beal.VariableOrbitRoomSafeSplit
import Mathlib.Tactic

/-! # Parity and cancellation over an arbitrary splitting field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeSigns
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

open VariableOrbitRoomSafeSplit (value)
variable (χ : (ZMod (p*q))ˣ →* K)

omit [CharP K q] in
theorem rotate (f : U → ℤ) (a : U) (ha : a * a = 1) :
    value χ (fun u => f (a*u)) = (χ a:K) * value χ f := by
  unfold value
  rw [mul_sum]
  symm
  refine Fintype.sum_bijective _ (Group.mulLeft_bijective a) _ _ ?_
  intro u
  simp only [←mul_assoc,ha,one_mul,map_mul]
  ring

omit [CharP K q] in
theorem projected (f : U → ℤ) :
    value χ (VariableOrbitCMKernel.fold h f) =
      (1-(χ (-1):K)) * (1+(χ (-exponent h):K)) * value χ f := by
  have sq : exponent h * exponent h = 1 := Units.ext (residue_square h)
  have first : value χ (fun u => f (-u)) = (χ (-1):K) * value χ f := by
    simpa only [neg_one_mul] using rotate χ f (-1) (by simp)
  have second := rotate χ f (-exponent h) (by rw [neg_mul_neg,sq])
  have third := rotate χ f (exponent h) sq
  have rel : (χ (exponent h):K) = (χ (-1):K) * (χ (-exponent h):K) := by
    rw [← map_mul, neg_one_mul, neg_neg]
  have decomp : value χ (VariableOrbitCMKernel.fold h f) =
      value χ f - value χ (fun u => f (-u)) +
        (value χ (fun u => f (-exponent h * u)) - value χ (fun u => f (exponent h * u))) := by
    simp only [value,VariableOrbitCMKernel.fold,Int.cast_sub,Int.cast_add,add_mul,sub_mul,
      sum_add_distrib,sum_sub_distrib]
  rw [decomp,first,second,third,rel]
  ring

omit [CharP K q] in
theorem formula : value χ (kernel h) =
    4 + (1-(χ (-1):K)) * (1+(χ (-exponent h):K)) *
      value χ (fun u => x p q u - delta u) := by
  rw [← projected]
  have d : value χ (fun u => 4 * delta u) = 4 := by
    simp [value,delta,ite_mul,mul_ite]
  unfold value at *
  simp only [kernel,Int.cast_add,add_mul,sum_add_distrib]
  exact congrArg (· + _) d

theorem signs (oq : Odd q) (χ : U →* K) (hz : value χ (kernel h) = 0) :
    χ (-1) = -1 ∧ χ (-exponent h) = 1 ∧ χ (exponent h) = -1 := by
  change value χ (kernel h) = 0 at hz
  rw [formula] at hz
  have two : (2:K) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, CharP.cast_eq_zero_iff K q]
    intro dvd
    exact hq.out.ne_one (Nat.eq_one_of_dvd_coprimes oq.coprime_two_right (dvd_refl q) dvd)
  have four : (4:K) ≠ 0 := by
    rw [show (4:K) = 2*2 by norm_num]
    exact mul_ne_zero two two
  have pm (a : U) (sq : a*a=1) : (χ a:K) = 1 ∨ (χ a:K) = -1 := by
    apply sq_eq_one_iff.mp
    rw [pow_two,←map_mul,sq,map_one]
  have a : χ (-1) = -1 := by
    rcases pm (-1) (by simp) with eq|eq
    · rw [eq,sub_self,zero_mul,zero_mul,add_zero] at hz
      exact (four hz).elim
    · exact eq
  have b : χ (-exponent h) = 1 := by
    rcases pm (-exponent h) (by rw [neg_mul_neg];exact Units.ext (residue_square h)) with eq|eq
    · exact eq
    · rw [eq,add_neg_cancel,mul_zero,zero_mul,add_zero] at hz
      exact (four hz).elim
  refine ⟨a,b,?_⟩
  calc
    _ = χ ((-1) * (-exponent h)) := by rw [neg_one_mul,neg_neg]
    _ = -1 := by rw [map_mul,a,b,mul_one]

#print axioms projected
#print axioms formula
#print axioms signs

end
end Proofs.Beal.VariableOrbitRoomSafeSigns
