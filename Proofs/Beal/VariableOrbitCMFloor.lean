module

public import Proofs.Beal.VariableOrbitCMOddConductor
import Mathlib.Tactic

/-! # Integer quotient weights for the mixed character values -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMFloor
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open NumberField
open Finset DirichletCharacter
open VariableAwayFields (Range residue residue_spec residue_square)
open VariableOrbitZeta (Character primitiveL)
open VariableOrbitCMSelection (selected)
open VariableOrbitParity (primitiveBernoulli oddChars)
open scoped Classical

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)

open SeventeenParityValues (firstBernoulli)
open VariableAwayFields (exponent)

def t (q : ℕ) {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) : ℤ := ((u:ZMod N).val / q : ℕ)

theorem lift {N m : ℕ} [NeZero N] [NeZero m] (dv : m ∣ N) (χ : Character N)
    (cond : χ.conductor=m) :
    ∃ ψ : Character m, changeLevel dv ψ = χ ∧ firstBernoulli ψ = primitiveBernoulli χ := by
  subst m
  exact ⟨χ.primitiveCharacter,χ.changeLevel_primitiveCharacter,rfl⟩

theorem weighted {N : ℕ} [NeZero N] (χ : Character N) :
    (∑ u : (ZMod N)ˣ, ((u:ZMod N).val:ℂ) * χ (u:ZMod N)) = (N:ℂ)*firstBernoulli χ := by
  rw [firstBernoulli,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  apply Fintype.sum_of_injective (fun u : (ZMod N)ˣ => (u:ZMod N)) Units.val_injective
  · intro a out
    have non : ¬IsUnit a := fun h => out ⟨h.unit,h.unit_spec⟩
    rw [χ.map_nonunit non,mul_zero]
  · exact fun _ => rfl

theorem mod_mul {m N : ℕ} [NeZero m] [NeZero N] (dv : m ∣ N)
    (v u : (ZMod N)ˣ) (hv : ((v:ZMod N).val:ZMod m) = 1) :
    ((v*u: (ZMod N)ˣ) : ZMod N).val % m = (u:ZMod N).val % m := by
  have eq : ZMod.castHom dv (ZMod m) ((v:ZMod N)*(u:ZMod N)) =
      ZMod.castHom dv (ZMod m) (u:ZMod N) := by
    rw [map_mul,ZMod.castHom_apply,ZMod.cast_eq_val,hv,one_mul]
  simp only [ZMod.castHom_apply,ZMod.cast_eq_val] at eq
  have val := congrArg ZMod.val eq
  simp only [ZMod.val_natCast] at val
  exact val

private theorem remainder (χ : Character (p*q)) (sel : χ ∈ selected h) :
    (∑ u : (ZMod (p*q))ˣ, (((u:ZMod (p*q)).val % q : ℕ):ℂ) * χ (u:ZMod (p*q))) = 0 := by
  apply eq_zero_of_mul_eq_self_left (show (-1:ℂ) ≠ 1 by norm_num)
  rw [mul_sum]
  have neg : χ ((exponent h):ZMod (p*q)) = -1 :=
    ((VariableOrbitCMOddConductor.signs h χ).mp sel).1
  refine Fintype.sum_bijective _ (Group.mulLeft_bijective (exponent h)) _ _ ?_
  intro u
  rw [mod_mul (dvd_mul_left q p) (exponent h) u (residue_spec h).2,
    Units.val_mul,map_mul,neg]
  ring

theorem mixed (χ : Character (p*q)) (sel : χ ∈ selected h) (cond : χ.conductor=p*q) :
    (∑ u : (ZMod (p*q))ˣ, (t q u:ℂ) * χ (u:ZMod (p*q))) = (p:ℂ)*primitiveBernoulli χ := by
  obtain ⟨ψ,eq,prim⟩ := lift (dvd_refl _) χ cond
  rw [changeLevel_self] at eq
  subst ψ
  apply mul_left_cancel₀ (show (q:ℂ) ≠ 0 by exact_mod_cast hq.out.ne_zero)
  rw [← prim,←mul_assoc,mul_comm (q:ℂ) (p:ℂ),←Nat.cast_mul,←weighted,
    ←zero_add ((q:ℂ)*_),←remainder h χ sel,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [←mul_assoc,←add_mul,t,Int.cast_natCast,←Nat.cast_mul,←Nat.cast_add,Nat.mod_add_div]

#print axioms weighted
#print axioms mixed

end
end Proofs.Beal.VariableOrbitCMFloor
