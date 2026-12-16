module

public import Proofs.Beal.VariableOrbitRoomTeichPower
public import Proofs.Beal.VariableOrbitCMRefine
import all Proofs.Beal.VariableOrbitCMLift
import Mathlib.Tactic

/-! # Convolution determinant and its single vanishing character at any precision -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomTeichLine
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Matrix Finset
open VariableOrbitCMGroupDet (conv)
open VariableOrbitCMRefine (dimension)
open VariableOrbitRoomTeichPower (raw red value)
set_option synthInstance.maxHeartbeats 200000

variable {N q : ℕ} [NeZero N] [hq : Fact q.Prime] (m : ℕ)
local notation "U" => (ZMod N)ˣ
local notation "R" => ZMod (q^(m+1))

variable (t : (ZMod N)ˣ → ℤ) (ψ : (ZMod N)ˣ →* (ZMod (q^(m+1)))ˣ)

omit hq in
private theorem right (i : U) :
    ∑ j : U, (ψ j:R) * ((conv t) i j:R) = raw m t ψ * (ψ i:R) := by
  rw [raw,sum_mul]
  symm
  apply Fintype.sum_bijective (fun u => i*u) (Group.mulLeft_bijective i)
  intro u
  simp only [conv,Matrix.of_apply,mul_div_cancel_left,map_mul,Units.val_mul]
  ring

omit hq in
private theorem left (i : U) :
    ∑ j : U, (ψ j⁻¹:R) * ((conv t) j i:R) = raw m t ψ * (ψ i⁻¹:R) := by
  rw [raw,sum_mul]
  symm
  apply Fintype.sum_bijective (fun u => i/u)
    (show Function.Involutive (fun u : U => i/u) from fun u => div_div_cancel i u).bijective
  intro u
  simp only [conv,Matrix.of_apply,div_div_cancel,inv_div]
  rw [div_eq_mul_inv,map_mul,Units.val_mul]
  ring

private theorem unit_of_red {x : R} (nz : red q m x ≠ 0) : IsUnit x := by
  have ne : ¬q ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa only [red,ZMod.castHom_apply,ZMod.cast_eq_val] using nz
  have e := (ZMod.isUnit_natCast_iff_not_dvd_pow hq.out (Nat.succ_pos m)).mpr ne
  rwa [ZMod.natCast_zmod_val] at e

/-- A one-dimensional kernel pairs with its inverse, so the remaining factor is a unit. -/
theorem factor
    (rank : dimension q t + 1 = Fintype.card U)
    (good : ¬ q ∣ Fintype.card U)
    (zero : red q m (raw m t ψ) = 0) :
    ∃ u : Rˣ, ((conv t).det:R) = raw m t ψ * u := by
  let A := (Int.castRingHom R).mapMatrix (conv t)
  let v : U → R := fun i => ψ i
  let w : U → ZMod q := fun i => red q m (ψ i⁻¹:R)
  have eq : (fun i => ∑ j, v j • A i j) = raw m t ψ • v := funext (right m t ψ)
  have det := A.det_updateCol_sum 1 v
  have v1 : v 1 = 1 := by simp [v]
  rw [eq,det_updateCol_smul,v1,one_smul] at det
  have nz : IsUnit (A.updateCol 1 v).det := by
    apply unit_of_red m
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_updateCol]
    have redA : A.map (red q m) = (Int.castRingHom (ZMod q)).mapMatrix (conv t) := by
      ext i j
      simp only [A,RingHom.mapMatrix_apply,Matrix.map_apply,Int.coe_castRingHom,map_intCast]
    rw [redA]
    apply VariableOrbitCMLift.replace_column _ _ _ w rank
    · rw [Function.comp_apply,v1,map_one]
    · ext i
      have e := congrArg (red q m) (right m t ψ i)
      simp only [map_sum,map_mul,map_intCast,zero,zero_mul] at e
      simp only [mulVec,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,Int.coe_castRingHom,
        Function.comp_apply,v,Pi.zero_apply]
      simpa only [mul_comm] using e
    · ext i
      have e := congrArg (red q m) (left m t ψ i)
      simp only [map_sum,map_mul,map_intCast,zero,zero_mul] at e
      exact e
    · have pair (i : U) : w i * ((red q m) ∘ v) i = 1 := by
        simp only [Function.comp_apply,v,w,← map_mul,←Units.val_mul,←map_mul,
          inv_mul_cancel,map_one,Units.val_one]
      rw [dotProduct,sum_congr rfl (fun i _ => pair i),sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact fun z => good ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have e : ((conv t).det:R) = raw m t ψ * (A.updateCol 1 v).det := by
    rw [det]
    exact RingHom.map_det (Int.castRingHom R) (conv t)
  exact ⟨nz.unit,e⟩

theorem criterion (rank : dimension q t + 1 = Fintype.card U)
    (good : ¬q ∣ Fintype.card U) (zero : red q m (raw m t ψ) = 0) :
    (q:ℤ)^(m+1) ∣ (conv t).det ↔ raw m t ψ = 0 := by
  obtain ⟨u,eq⟩ := factor m t ψ rank good zero
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, eq]
  exact ⟨fun h => u.isUnit.mul_right_cancel (h.trans (zero_mul _).symm),
    fun h => by rw [h,zero_mul]⟩

theorem single (χ : U →* (ZMod q)ˣ) (rank : dimension q t + 1 = Fintype.card U)
    (good : ¬q ∣ Fintype.card U) (hz : VariableOrbitCMLine.zero t χ) :
    (q:ℤ)^(m+1) ∣ (conv t).det ↔ value (q:=q) m t χ = 0 :=
  criterion m t ((VariableOrbitRoomTeichPower.lift q m).comp χ) rank good
    (VariableOrbitRoomTeichPower.zero m t χ hz)

#print axioms factor
#print axioms criterion
#print axioms single

end
end Proofs.Beal.VariableOrbitRoomTeichLine
