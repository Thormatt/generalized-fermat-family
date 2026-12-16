module

public import Proofs.Beal.VariableOrbitOddSlopeDegree
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # Remove exactly one factor of q from the polynomial identity -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddLift
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitOddSlopeDegree (part anchor)
variable {q : ℕ} [hq : Fact q.Prime]
local notation "S" => ZMod (q^2)
local notation "F" => ZMod q

def π (q : ℕ) : ZMod (q^2) →+* ZMod q :=
  ZMod.castHom (dvd_pow_self q (by decide : 2≠0)) (ZMod q)

theorem scalar (x : S) : (q:S)*x = 0 ↔ π q x = 0 := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast,←Nat.cast_mul,ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff,sq]
  exact mul_dvd_mul_iff_left hq.out.ne_zero

theorem cancel (D : S[X]) : C (q:S)*D = 0 ↔ D.map (π q) = 0 := by
  constructor
  · intro h
    ext i
    have e := congrArg (fun p => AddMonoidAlgebra.coeff p i) h
    simpa only [coeff_C_mul,coeff_zero,coeff_map,scalar] using e
  intro h
  ext i
  have e := congrArg (fun p => AddMonoidAlgebra.coeff p i) h
  simpa only [coeff_C_mul,coeff_zero,coeff_map,scalar] using e

theorem divide (D : S[X]) (h : D.map (π q) = 0) : C (q:S) ∣ D := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have hi := congrArg (fun P => AddMonoidAlgebra.coeff P i) h
  simp only [coeff_map,coeff_zero] at hi
  obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective (D.coeff i)
  rw [←hn,map_natCast,ZMod.natCast_eq_zero_iff] at hi
  rw [←hn]
  exact map_dvd (Nat.castRingHom S) hi

theorem mod_q (a b : S) :
    (part q a b).map (π q) = (part q b a).map (π q) := by
  simp only [part,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,map_C,map_X,
    add_pow_char,mul_pow,← C_pow,ZMod.pow_card]
  exact mul_comm _ _

theorem lift (a b : S) : ∃ D : S[X], part q a b - part q b a = C (q:S)*D :=
  divide _ (by rw [Polynomial.map_sub,mod_q,sub_self])

theorem witness {a b : ℤ} (cop : IsCoprime a b) (odd : Odd q) {D : S[X]}
    (eq : part q (a:S) b - part q (b:S) a = C (q:S)*D) :
    ∃ t : F, (D.map (π q)).eval t = 0 ∧ ((part q (b:S) a).map (π q)).eval t ≠ 0 := by
  obtain ⟨x,hx,unit⟩ := anchor (R:=S) odd cop
  have e := congrArg (eval x) eq
  rw [eval_sub,hx,sub_self,eval_mul,eval_C,eq_comm,scalar] at e
  rw [hx] at unit
  refine ⟨π q x,?_,?_⟩
  · rwa [eval_map_apply]
  rw [eval_map_apply]
  obtain ⟨r,s,hs⟩ := unit
  have c := congrArg (π q) hs
  intro h
  simp [h] at c

#print axioms scalar
#print axioms cancel
#print axioms divide
#print axioms mod_q
#print axioms lift
#print axioms witness

end
end Proofs.Beal.VariableOrbitOddLift
