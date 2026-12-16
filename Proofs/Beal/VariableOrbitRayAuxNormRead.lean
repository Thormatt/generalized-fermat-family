module

public import Proofs.Beal.VariableOrbitRayAuxLowerSieve
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic

/-! # Norm readings via reversed minimal polynomials at arbitrary residue degrees -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxNormRead
open Algebra Polynomial
open VariableOrbitRayAuxLower (point Y Allowed)
noncomputable section
set_option maxHeartbeats 600000

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {L : Type*} [Field L] [Algebra (ZMod ℓ) L]
local notation "F" => ZMod ℓ

/-- The inputs are a monic minimal polynomial and a projective slope.
At infinity take the norm of the reduced generator. -/
def numerator (G : F[X]) (x : Option F) : F :=
  match x with
  | none => (-1)^G.natDegree * G.coeff 0
  | some t => G.reverse.eval t

def value (G : F[X]) (k : Bool) (x : Option F) : F :=
  numerator G x / (if k then numerator G none else 1)

open VariableOrbitRayAuxLowerSieve (symbol)

section Basis
variable (b : PowerBasis (ZMod ℓ) L)

theorem difference (a : F) :
    Algebra.norm F (algebraMap F L a - b.gen) = (minpoly F b.gen).eval a := by
  rw [norm_eq_matrix_det b.basis,map_sub,AlgHom.commutes,←charpoly_leftMulMatrix b,
    Matrix.eval_charpoly]
  rfl

theorem four :
    Algebra.norm F (4 - b.gen) = (minpoly F b.gen).eval 4 := by
  simpa only [map_ofNat] using difference b 4

/-- At t=0 the answer is still 1. Working with the reverse polynomial
keeps that slope and avoids division by t. -/
theorem finite (t : F) :
    Algebra.norm F (1 - b.gen * algebraMap F L t) =
      (minpoly F b.gen).reverse.eval t := by
  rw [norm_eq_matrix_det b.basis,map_sub,map_one,mul_comm b.gen,←Algebra.smul_def,
    map_smul,←charpoly_leftMulMatrix b, Matrix.reverse_charpoly,Matrix.charpolyRev,
    ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h] <;> exact mul_comm _ _

theorem infinite : Algebra.norm F b.gen = numerator (minpoly F b.gen) none := by
  rw [numerator,b.natDegree_minpoly]
  exact b.norm_gen_eq_coeff_zero_minpoly

theorem point_norm (x : Option F) :
    Algebra.norm F (point (algebraMap F L) x b.gen) = numerator (minpoly F b.gen) x := by
  cases x with
  | none => exact infinite b
  | some t => exact finite b t

variable [FiniteDimensional (ZMod ℓ) L]

theorem norm_Y (k : Bool) (x : Option F) :
    Algebra.norm F (Y (algebraMap F L) k x b.gen) = value (minpoly F b.gen) k x := by
  rw [Y,value,div_eq_mul_inv,map_mul,Algebra.norm_inv,point_norm,div_eq_mul_inv]
  cases k <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_one,infinite]

theorem norm_four (x : Option F) :
    Algebra.norm F (point (algebraMap F L) x b.gen / (4-b.gen)) =
      numerator (minpoly F b.gen) x / (minpoly F b.gen).eval 4 := by
  rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,four,point_norm,div_eq_mul_inv]

theorem unerased (k : Bool) (x : Option F) :
    Y (algebraMap F L) k x b.gen ≠ 0 ↔ value (minpoly F b.gen) k x ≠ 0 := by
  rw [←norm_Y,Algebra.norm_ne_zero_iff]

theorem read (q : ℕ) (k : Bool) (x : Option F) :
    symbol q ℓ L (Y (algebraMap F L) k x b.gen) =
      value (minpoly F b.gen) k x ^ ((ℓ-1)/q) := by
  rw [symbol,MonoidHom.pow_apply,←norm_Y]

end Basis

/-- The norm symbol is exactly the ordinary power-residue character
in the upper field. -/
theorem power [Finite L] {q : ℕ} (dv : q ∣ ℓ-1) (u : L) :
    algebraMap F L (symbol q ℓ L u) = u ^ ((Nat.card L - 1) / q) := by
  rw [symbol,MonoidHom.pow_apply,map_pow,Module.natCard_eq_pow_finrank (K := F),
    FiniteField.algebraMap_norm_eq_pow_sum,Nat.card_zmod,←pow_mul,
    ←geom_sum_mul_of_one_le hℓ.out.one_le,Nat.mul_div_assoc _ dv]

/-- An irreducible monic annihilator of the residue degree supplies
the power basis and polynomial needed by the finite verifier. -/
theorem basis_of_root [FiniteDimensional (ZMod ℓ) L] {d : L} {G : F[X]}
    (mon : G.Monic) (irr : Irreducible G) (root : aeval d G = 0)
    (deg : G.natDegree = Module.finrank F L) :
    ∃ b : PowerBasis F L, b.gen = d ∧ minpoly F b.gen = G := by
  have hi : IsIntegral F d := ⟨G,mon,root⟩
  have eq := (minpoly.eq_of_irreducible_of_monic irr root mon).symm
  have top : IntermediateField.adjoin F {d} = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_le le_top
    rw [IntermediateField.adjoin.finrank hi,eq,deg,IntermediateField.finrank_top']
  refine ⟨PowerBasis.ofAdjoinSimpleEqTop hi top,PowerBasis.ofAdjoinSimpleEqTop_gen hi top,?_⟩
  simpa only [PowerBasis.ofAdjoinSimpleEqTop_gen] using eq

/-- Evaluate the entire finite obstruction in the prime field from
the supplied minimal polynomials. -/
theorem match_iff [FiniteDimensional (ZMod ℓ) L]
    {I J : Type*} [Fintype I] {q : ℕ} {k : Bool} {e : I → ZMod q}
    (d : J → L) (w : I → J → F) (G : J → F[X])
    (basis : ∀ j, ∃ b : PowerBasis F L, b.gen = d j ∧ minpoly F b.gen = G j) :
    VariableOrbitRayAuxLower.Match (algebraMap F L) (symbol q ℓ L) d w k e ↔
      ∃ (x : Option F) (c : F), Allowed x ∧ ∀ j, value (G j) k x ≠ 0 →
        value (G j) k x ^ ((ℓ-1)/q) * ∏ i, w i j ^ (e i).val = c := by
  unfold VariableOrbitRayAuxLower.Match
  refine exists_congr fun x => exists_congr fun c =>
    and_congr_right fun _ => forall_congr' fun j => ?_
  obtain ⟨b,hb,hg⟩ := basis j
  rw [←hb,←hg,unerased,read]

#print axioms difference
#print axioms finite
#print axioms infinite
#print axioms norm_four
#print axioms unerased
#print axioms read
#print axioms power
#print axioms basis_of_root
#print axioms match_iff

end
end Proofs.Beal.VariableOrbitRayAuxNormRead
