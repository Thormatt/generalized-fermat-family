module

public import Proofs.Beal.VariableOrbitCMGroupDet
public import Proofs.Beal.VariableOrbitCMPerturb
import Mathlib.Tactic

/-! # Lifting a single null character modulo the prime squared -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMLift
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open Matrix Finset

open VariableOrbitCMGroupDet (conv)

/-- A rank defect of exactly one disappears after replacing a column
when the two kernel vectors pair nontrivially. -/
private theorem replace_column {I k : Type} [Fintype I] [DecidableEq I] [Field k]
    (M : Matrix I I k) (i : I) (v w : I → k)
    (rank : M.rank+1=Fintype.card I) (vi : v i=1)
    (right : M *ᵥ v=0) (left : w ᵥ* M=0) (pairing : w ⬝ᵥ v ≠ 0) :
    (M.updateCol i v).det ≠ 0 := by
  have nv : v ≠ 0 := by intro e; simp [e] at vi
  have dim : Module.finrank k (LinearMap.ker M.mulVecLin) = 1 := by
    have eq := M.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at eq
    unfold Matrix.rank at rank
    omega
  have gen : Submodule.span k {v} = LinearMap.ker M.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker,mulVecLin_apply,right]
    rw [dim,finrank_span_singleton nv]
  have kernel (z : I → k) (hz : (M.updateCol i v) *ᵥ z=0) : z=0 := by
    have eq := congrArg (fun a => w ⬝ᵥ a) hz
    change w ⬝ᵥ ((M.updateCol i v) *ᵥ z) = w ⬝ᵥ 0 at eq
    rw [dotProduct_mulVec,vecMul_updateCol,left,dotProduct_zero] at eq
    change Pi.single i (w ⬝ᵥ v) ⬝ᵥ z = 0 at eq
    rw [single_dotProduct] at eq
    have zi := (mul_eq_zero.mp eq).resolve_left pairing
    have mem : z ∈ LinearMap.ker M.mulVecLin := by
      rw [LinearMap.mem_ker,mulVecLin_apply,←hz]
      ext j
      change ∑ l, M j l * z l = ∑ l, (M.updateCol i v) j l * z l
      apply sum_congr rfl
      intro l _
      by_cases e : l=i
      · rw [e,zi,mul_zero,mul_zero]
      rw [updateCol_ne e]
    rw [←gen,Submodule.mem_span_singleton] at mem
    obtain ⟨a,rfl⟩ := mem
    rw [Pi.smul_apply,vi,smul_eq_mul,mul_one] at zi
    rw [zi,zero_smul]
  apply IsUnit.ne_zero
  rw [← isUnit_iff_isUnit_det, ←mulVec_injective_iff_isUnit]
  intro a b eq
  exact sub_eq_zero.mp (kernel _ (by rw [mulVec_sub,eq,sub_self]))

variable {N q : ℕ} [NeZero N] [hq : Fact q.Prime]
local notation "U" => (ZMod N)ˣ
local notation "R" => ZMod (q^2)

def value (t : U → ℤ) (χ : U →* Rˣ) : R := ∑ u : U, (t u:R) * (χ u:R)

abbrev red (q : ℕ) : ZMod (q^2) →+* ZMod q :=
  ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q)

variable (t : (ZMod N)ˣ → ℤ) (χ : (ZMod N)ˣ →* (ZMod (q^2))ˣ)

omit hq in
private theorem right (i : U) :
    ∑ j : U, (χ j:R) * ((conv t) i j:R) = value t χ * (χ i:R) := by
  rw [value,sum_mul]
  symm
  apply Fintype.sum_bijective (fun u => i*u) (Group.mulLeft_bijective i)
  intro u
  simp only [conv,Matrix.of_apply,mul_div_cancel_left,map_mul,Units.val_mul]
  ring

omit hq in
private theorem left (i : U) :
    ∑ j : U, (χ j⁻¹:R) * ((conv t) j i:R) = value t χ * (χ i⁻¹:R) := by
  rw [value,sum_mul]
  symm
  apply Fintype.sum_bijective (fun u => i/u)
    (show Function.Involutive (fun u : U => i/u) from fun u => div_div_cancel i u).bijective
  intro u
  simp only [conv,Matrix.of_apply,div_div_cancel,inv_div]
  rw [div_eq_mul_inv,map_mul,Units.val_mul]
  ring

private theorem unit_of_red {x : R} (nz : red q x ≠ 0) : IsUnit x := by
  have ne : ¬q ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa only [red,ZMod.castHom_apply,ZMod.cast_eq_val] using nz
  have e := (ZMod.isUnit_natCast_iff_not_dvd_pow hq.out (by decide : 0<2)).mpr ne
  rwa [ZMod.natCast_zmod_val] at e

theorem criterion
    (rank : ((Int.castRingHom (ZMod q)).mapMatrix (conv t)).rank + 1 = Fintype.card U)
    (good : ¬ q ∣ Fintype.card U)
    (zero : red q (value t χ) = 0) :
    (q:ℤ)^2 ∣ (conv t).det ↔ value t χ = 0 := by
  let A := (Int.castRingHom R).mapMatrix (conv t)
  let v : U → R := fun i => χ i
  let w : U → ZMod q := fun i => red q (χ i⁻¹:R)
  have eq : (fun i => ∑ j, v j • A i j) = value t χ • v := funext (right t χ)
  have det := A.det_updateCol_sum 1 v
  have v1 : v 1 = 1 := by simp [v]
  rw [eq,det_updateCol_smul,v1,one_smul] at det
  have nz : IsUnit (A.updateCol 1 v).det := by
    apply unit_of_red
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_updateCol]
    have redA : A.map (red q) = (Int.castRingHom (ZMod q)).mapMatrix (conv t) := by
      ext i j
      simp only [A,RingHom.mapMatrix_apply,Matrix.map_apply,Int.coe_castRingHom,map_intCast]
    rw [redA]
    apply replace_column _ _ _ w rank
    · rw [Function.comp_apply,v1,map_one]
    · ext i
      have e := congrArg (red q) (right t χ i)
      simp only [map_sum,map_mul,map_intCast,zero,zero_mul] at e
      simp only [mulVec,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,Int.coe_castRingHom,
        Function.comp_apply,v,Pi.zero_apply]
      simpa only [mul_comm] using e
    · ext i
      have e := congrArg (red q) (left t χ i)
      simp only [map_sum,map_mul,map_intCast,zero,zero_mul] at e
      exact e
    · have pair (i : U) : w i * ((red q) ∘ v) i = 1 := by
        simp only [Function.comp_apply,v,w,← map_mul,←Units.val_mul,←map_mul,
          inv_mul_cancel,map_one,Units.val_one]
      rw [dotProduct,sum_congr rfl (fun i _ => pair i),sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact fun z => good ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have e : ((conv t).det:R) = value t χ * (A.updateCol 1 v).det := by
    rw [det]
    exact RingHom.map_det (Int.castRingHom R) (conv t)
  rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd,e]
  constructor
  · intro h
    exact nz.mul_right_cancel (h.trans (zero_mul _).symm)
  · intro h
    rw [h,zero_mul]

#print axioms criterion

end
end Proofs.Beal.VariableOrbitCMLift
