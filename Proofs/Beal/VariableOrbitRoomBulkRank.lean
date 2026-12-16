module

public import Proofs.Beal.VariableOrbitRoomPowerCharge
public import Proofs.Beal.VariableOrbitCMRefine
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! # The total first-layer loss via the rank of the integer convolution -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomBulkRank
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Finset Matrix
open scoped Classical
open VariableWitt (ρ)
open VariableOrbitRoomSplitField (F O enough)
open VariableOrbitRoomSplitProduct (eig convolution)
open VariableOrbitRoomPowerCharge (bulk)
open VariableOrbitRoomPowerRational (near)
open VariableOrbitRoomRealDefect (score)
open VariableOrbitCMRefine (dimension)
open VariableOrbitCMGroupDet (conv)
open VariableOrbitCMKernel (kernel)

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 240000

section Matrix
variable {ι A B : Type*} [Fintype ι] [DecidableEq ι]

private theorem diag [CommRing A] [CommRing B] (f : A →+* B) (w : ι → A) :
    f.mapMatrix (diagonal w) = diagonal (fun j => f (w j)) := by
  ext i j
  simp [diagonal_apply, apply_ite f]

variable [Field A] [Field B]

private theorem preserve (U V : Matrix ι ι A) (hu : IsUnit U) (hv : IsUnit V)
    (M : Matrix ι ι A) : (U * M * V).rank = M.rank := by
  rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hv),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hu)]

open Matrix.TransvectionStruct in
theorem scalar_extension (f : A →+* B) (M : Matrix ι ι A) :
    (f.mapMatrix M).rank = M.rank := by
  obtain ⟨L,L',w,h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have unit (T : List (TransvectionStruct ι A)) : IsUnit (T.map toMatrix).prod :=
    IsUnit.of_mul_eq_one _ (prod_mul_reverse_inv_prod T)
  rw [h,map_mul,map_mul,preserve _ _ ((unit L).map f.mapMatrix) ((unit L').map f.mapMatrix),
    preserve _ _ (unit L) (unit L'),diag,rank_diagonal,rank_diagonal]
  simp [map_eq_zero_iff _ f.injective]

end Matrix

variable {N p q : ℕ} [NeZero N] [Fact q.Prime]
local notation "U" => (ZMod N)ˣ
local notation "D" => DirichletCharacter (O q N) N

private theorem nonzero (good : ¬q ∣ N.totient) (φ : U ≃ D) :
    (Matrix.of fun i j : U => ρ q (F q N) (φ j (i : ZMod N))).det ≠ 0 := by
  let _ := enough q N good
  let π := ρ q (F q N)
  let T : Matrix U U (O q N) := Matrix.of fun i j => φ j (i : ZMod N)
  let S : Matrix U U (O q N) := Matrix.of fun i j => φ i ((j⁻¹ : U) : ZMod N)
  have inv : T * S = diagonal (fun _ => (N.totient:O q N)) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply,T,S,of_apply,←map_mul]
    rw [Equiv.sum_comp φ (fun χ : D => χ ((i:ZMod N) * ↑(j⁻¹:U))),
      DirichletCharacter.sum_characters_eq,diagonal_apply]
    have iff : ((i:ZMod N) * ↑(j⁻¹:U) = 1) ↔ i = j := by
      change (↑(i*j⁻¹) : ZMod N) = (↑(1:U) : ZMod N) ↔ _
      rw [Units.val_inj, mul_inv_eq_one]
    simp only [iff]
  have hd := congrArg Matrix.det (congrArg π.mapMatrix inv)
  rw [map_mul,diag,det_mul,det_diagonal] at hd
  change (π.mapMatrix T).det ≠ 0
  intro bad
  rw [bad,zero_mul] at hd
  apply (prod_ne_zero_iff.mpr _ : (∏ _ : U, π (N.totient : O q N)) ≠ 0) hd.symm
  intro _ _
  rw [map_natCast,Ne,CharP.cast_eq_zero_iff (F q N) q]
  exact good

theorem dimension_add (good : ¬q ∣ N.totient) (t : U → ℤ) :
    #{χ : D | (q:O q N) ∣ eig t χ} + dimension q t = Fintype.card U := by
  let _ := enough q N good
  let φ : U ≃ D := (DirichletCharacter.mulEquiv_units (O q N) N).some.symm.toEquiv
  let π := ρ q (F q N)
  let T : Matrix U U (F q N) := Matrix.of fun i j => π (φ j (i : ZMod N))
  have nt : T.det ≠ 0 := nonzero good φ
  let M := (Int.castRingHom (F q N)).mapMatrix (conv t)
  let w := fun j => π (eig t (φ j))
  have eq : M * T = T * diagonal w := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply,mul_diagonal]
    have e := congrArg π (convolution t (φ j) i)
    simp only [map_sum,map_mul,map_intCast] at e
    exact e
  have r : dimension q t = (diagonal w).rank := by
    have a := congrArg Matrix.rank eq
    rw [rank_mul_eq_left_of_det_ne_zero _ _ nt,rank_mul_eq_right_of_det_ne_zero _ _ nt] at a
    let f : ZMod q →+* F q N := ZMod.castHom dvd_rfl (F q N)
    have v : f.mapMatrix ((Int.castRingHom (ZMod q)).mapMatrix (conv t)) = M := by
      refine Matrix.ext fun i j => ?_
      simp [M]
    rw [←a,←v,scalar_extension]
    rfl
  have count : #{χ : D | (q:O q N) ∣ eig t χ} = #{i : U | w i = 0} := by
    symm
    apply card_bij' (fun i _ => φ i) (fun χ _ => φ.symm χ)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (VariableWitt.kernel q (F q N) _).mp (mem_filter.mp hi).2⟩
    · intro χ hχ
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [show w (φ.symm χ) = π (eig t χ) by simp only [w,φ.apply_symm_apply]]
      exact (VariableWitt.kernel q (F q N) _).mpr (mem_filter.mp hχ).2
    · simp
    · simp
  rw [count,r,rank_diagonal,Fintype.card_subtype]
  exact (card_filter_add_card_filter_not (s:=univ) (fun i : U => w i = 0)).trans card_univ

theorem formula [Fact p.Prime] (h : VariableAwayFields.Range p q) (cop : (p:ZMod q) ≠ 1) :
    bulk p q + near h 1 + dimension q (kernel h) =
      score p q + Fintype.card (ZMod (p*q))ˣ := by
  have good := VariableOrbitCMRational.tame h cop
  rw [ZMod.card_units_eq_totient] at good
  have loss : VariableOrbitRoomScoreFourth.zeros h 1 + dimension q (kernel h) =
      Fintype.card (ZMod (p*q))ˣ := by
    simp only [VariableOrbitRoomScoreFourth.zeros,pow_one]
    exact dimension_add good _
  rw [VariableOrbitRoomPowerRational.split] at loss
  rw [(VariableOrbitRoomPowerCharge.formula h).1]
  omega

#print axioms scalar_extension
#print axioms dimension_add
#print axioms formula

end
end Proofs.Beal.VariableOrbitRoomBulkRank
