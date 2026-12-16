module

public import Proofs.Beal.VariableOrbitCMFloor
public import Proofs.Beal.VariableOrbitCMPrimitive
import Mathlib.Tactic

/-! # Residue weights and the projection to conductor p -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMPure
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

open VariableOrbitCMFourier (characters)
open VariableOrbitCMPrimitive (factors)

def s (p : ℕ) {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) : ℤ := ((u:ZMod N).val % p : ℕ)

abbrev H (p q : ℕ) := (ZMod.unitsMap (dvd_mul_right p q)).ker

private theorem average {U V : Type} [CommGroup U] [CommGroup V] [Fintype U] [Fintype V]
    (φ : U →* V) (surj : Function.Surjective φ) (f : V → ℂ) :
    ∑ u : U, f (φ u) = (Nat.card φ.ker:ℂ) * ∑ v : V, f v := by
  have tr (v : V) : ∑ u, f (φ u * v) = ∑ u, f (φ u) := by
    obtain ⟨a,rfl⟩ := surj v
    exact Fintype.sum_bijective _ (Group.mulRight_bijective a) _ _
      (fun x => congrArg f (map_mul φ x a).symm)
  have mv (u : U) : ∑ v, f (φ u * v) = ∑ v, f v :=
    Fintype.sum_bijective _ (Group.mulLeft_bijective (φ u)) _ _ (fun _ => rfl)
  have eq := sum_comm (s:=univ) (t:=univ) (f:=fun (v : V) (u : U) => f (φ u * v))
  simp only [tr,mv,sum_const,nsmul_eq_mul,card_univ,←Nat.card_eq_fintype_card] at eq
  apply mul_left_cancel₀ (show (Nat.card V:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [eq,← mul_assoc,mul_comm (Nat.card V:ℂ),← Nat.cast_mul,
    Subgroup.card_ker_mul_card_of_surjective surj]

include h in
theorem size : Nat.card (H p q) = q-1 := by
  have eq := Subgroup.card_ker_mul_card_of_surjective
    (ZMod.unitsMap_surjective (dvd_mul_right p q))
  rw [Nat.card_eq_fintype_card (α:=(ZMod p)ˣ),ZMod.card_units_eq_totient,
    Nat.card_eq_fintype_card (α:=(ZMod (p*q))ˣ),ZMod.card_units_eq_totient,
    Nat.totient_mul ((Nat.coprime_primes hp.out hq.out).mpr h.ne.symm),
    Nat.totient_prime hp.out,Nat.totient_prime hq.out,mul_comm (p-1)] at eq
  exact Nat.mul_right_cancel (Nat.sub_pos_of_lt hp.out.one_lt) eq

include h in
theorem small (χ : Character (p*q)) (cond : χ.conductor=p) :
    (∑ u : H p q, χ (u.val:ZMod (p*q))) = (q:ℂ)-1 ∧
    (∑ u : (ZMod (p*q))ˣ, (s p u:ℂ) * χ (u:ZMod (p*q))) =
      ((q:ℂ)-1)*p*primitiveBernoulli χ := by
  have sel := (factors (dvd_mul_right p q) χ).mpr
    ((mem_conductorSet_iff_conductor_dvd χ (dvd_mul_right p q)).mpr (dvd_of_eq cond))
  have one := (VariableOrbitCMFourier.mem _ χ).mp sel
  constructor
  · rw [sum_congr rfl (fun u _ => one u.val u.property)]
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one,←Nat.card_eq_fintype_card,size h,
      Nat.cast_sub hq.out.one_le,Nat.cast_one]
  obtain ⟨ψ,eq,prim⟩ := VariableOrbitCMFloor.lift (dvd_mul_right p q) χ cond
  have avg := average _ (ZMod.unitsMap_surjective (dvd_mul_right p q))
    (fun i : (ZMod p)ˣ => ((i:ZMod p).val:ℂ)*ψ (i:ZMod p))
  rw [VariableOrbitCMFloor.weighted,prim,size h,Nat.cast_sub hq.out.one_le,
    Nat.cast_one,←mul_assoc] at avg
  rw [← avg,← eq]
  refine sum_congr rfl fun u _ => ?_
  rw [changeLevel_eq_cast_of_dvd,ZMod.unitsMap_val,ZMod.cast_eq_val,
    ZMod.val_natCast,s,Int.cast_natCast]

theorem mixed (χ : Character (p*q)) (cond : χ.conductor=p*q) :
    (∑ u : H p q, χ (u.val:ZMod (p*q))) = 0 ∧
    (∑ u : (ZMod (p*q))ˣ, (s p u:ℂ) * χ (u:ZMod (p*q))) = 0 := by
  have out : χ ∉ characters (H p q) := by
    rw [factors]
    intro fac
    have dv := conductor_dvd_of_mem_conductorSet χ fac
    rw [cond] at dv
    exact hq.out.not_dvd_one (Nat.dvd_of_mul_dvd_mul_left hp.out.pos (by simpa using dv))
  constructor
  · convert! VariableOrbitCMFourier.sum_zero _ out using 1
    congr 2
    exact Subsingleton.elim ..
  rw [VariableOrbitCMFourier.mem] at out
  push Not at out
  obtain ⟨v,hv,ne⟩ := out
  have red : ((v:ZMod (p*q)).val:ZMod p) = 1 := by
    have e := congrArg Units.val (show ZMod.unitsMap (dvd_mul_right p q) v = 1 from hv)
    rwa [ZMod.unitsMap_val,ZMod.cast_eq_val,Units.val_one] at e
  apply eq_zero_of_mul_eq_self_left ne
  rw [mul_sum]
  refine Fintype.sum_bijective _ (Group.mulLeft_bijective v) _ _ ?_
  intro u
  rw [s,s,VariableOrbitCMFloor.mod_mul (dvd_mul_right p q) v u red,Units.val_mul,map_mul]
  ring

#print axioms size
#print axioms small
#print axioms mixed

end
end Proofs.Beal.VariableOrbitCMPure
