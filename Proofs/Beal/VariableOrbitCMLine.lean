module

public import Proofs.Beal.VariableOrbitCMGroupDet
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! # A character over the prime field from a one-dimensional convolution kernel -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMLine
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open Finset
open VariableOrbitCMGroupDet (conv)

variable {N q : ℕ} [NeZero N] [hq : Fact q.Prime]
local notation "U" => (ZMod N)ˣ

def zero (t : U → ℤ) (χ : U →* (ZMod q)ˣ) : Prop :=
  (∑ a : U, (t a:ZMod q) * (χ a:ZMod q)) = 0

def space (q : ℕ) [Fact q.Prime] (t : U → ℤ) : Submodule (ZMod q) (U → ZMod q) :=
  LinearMap.ker ((conv t).map (Int.castRingHom (ZMod q))).mulVecLin

theorem mem (t : U → ℤ) (v : U → ZMod q) :
    v ∈ space q t ↔ ∀ i : U, ∑ a : U, (t a:ZMod q) * v (i*a) = 0 := by
  rw [space,LinearMap.mem_ker,Matrix.mulVecLin_apply,funext_iff]
  apply forall_congr'
  intro i
  change (∑ j : U, (t (j/i):ZMod q) * v j) = 0 ↔ _
  have eq : (∑ a : U, (t a:ZMod q) * v (i*a)) = ∑ j : U, (t (j/i):ZMod q) * v j :=
    Fintype.sum_bijective (fun a => i*a) (Group.mulLeft_bijective i) _ _
      (fun a => by rw [mul_div_cancel_left])
  rw [eq]

theorem character (t : U → ℤ) (χ : U →* (ZMod q)ˣ) :
    zero t χ ↔ (fun i => (χ i:ZMod q)) ∈ space q t := by
  rw [zero,mem]
  constructor
  · intro eq i
    simp_rw [map_mul,Units.val_mul,mul_left_comm (t _:ZMod q) (χ i:ZMod q)]
    rw [← mul_sum,eq,mul_zero]
  · intro all
    simpa only [one_mul] using all 1

private theorem line (t : U → ℤ)
    (lost : ((conv t).map (Int.castRingHom (ZMod q))).rank + 1 = Fintype.card U) :
    ∃ v : U → ZMod q, v ∈ space q t ∧ v ≠ 0 ∧
      ∀ w ∈ space q t, ∃ c : ZMod q, ∀ i, c * v i = w i := by
  let X := (conv t).map (Int.castRingHom (ZMod q))
  have dim : Module.finrank (ZMod q) (space q t) = 1 := by
    have h := X.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, ← lost] at h
    exact Nat.add_left_cancel h
  obtain ⟨v,nz,all⟩ := finrank_eq_one_iff'.mp dim
  refine ⟨v.val,v.property,fun eq => nz (Subtype.ext eq),?_⟩
  intro w hw
  obtain ⟨c,hc⟩ := all ⟨w,hw⟩
  exact ⟨c,fun i => congrFun (congrArg Subtype.val hc) i⟩

theorem unique (t : U → ℤ)
    (lost : ((conv t).map (Int.castRingHom (ZMod q))).rank + 1 = Fintype.card U) :
    ∃! χ : U →* (ZMod q)ˣ, zero t χ := by
  obtain ⟨v,hv,nz,all⟩ := line t lost
  have shift (a : U) : (fun i => v (a*i)) ∈ space q t := by
    rw [mem]
    intro i
    simp only [← mul_assoc]
    exact (mem t v).mp hv (a*i)
  choose f hf using fun a => all _ (shift a)
  have base : v 1 ≠ 0 := by
    intro eq
    apply nz
    funext i
    simpa only [eq,mul_zero,mul_one,Pi.zero_apply] using (hf i 1).symm
  have rel (i : U) : f i * v 1 = v i := by simpa only [mul_one] using hf i 1
  let ψ : U →* ZMod q := {
    toFun := f
    map_one' := mul_right_cancel₀ base ((rel 1).trans (one_mul (v 1)).symm)
    map_mul' := by
      intro a b
      apply mul_right_cancel₀ base
      rw [rel,mul_assoc,rel,hf]
  }
  refine ⟨ψ.toHomUnits,?_,?_⟩
  · change (∑ a, (t a:ZMod q)*f a) = 0
    apply mul_right_cancel₀ base
    rw [sum_mul,zero_mul]
    simp_rw [mul_assoc,rel]
    simpa only [one_mul] using (mem t v).mp hv 1
  · intro χ hχ
    obtain ⟨c,hc⟩ := all _ ((character t χ).mp hχ)
    have hc1 : c * v 1 = 1 := by simpa only [map_one,Units.val_one] using hc 1
    apply MonoidHom.ext
    intro i
    apply Units.ext
    change (χ i : ZMod q) = f i
    rw [←hc,←rel i,mul_left_comm,hc1,mul_one]

#print axioms mem
#print axioms character
#print axioms unique

end
end Proofs.Beal.VariableOrbitCMLine
