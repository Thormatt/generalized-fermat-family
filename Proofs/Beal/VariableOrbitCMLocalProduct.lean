module

public import Proofs.Beal.VariableOrbitCMFourier
import Mathlib.Tactic

/-! # A prime Euler denominator from a period in the quotient -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMLocalProduct
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset DirichletCharacter
open VariableOrbitZeta (Character)
open scoped Classical
variable {N : ℕ} [NeZero N]
local notation "U" => (ZMod N)ˣ
variable (H : Subgroup (ZMod N)ˣ)
set_option maxHeartbeats 1800000
open VariableOrbitCMFourier (characters)
open Polynomial (nthRootsFinset mem_nthRootsFinset)
variable {f g : ℕ} {a : (ZMod N)ˣ}
  (pos : 0<f) (per : ∀ k : ℕ, a^k ∈ H ↔ f ∣ k)
  (size : (characters H).card = f*g)
include pos per size

theorem count {u : ℂ} (hu : u^f=1) :
    ((characters H).filter (fun χ => χ (a:ZMod N)=u)).card=g := by
  have un : u≠0 := fun e => zero_ne_one ((zero_pow pos.ne').symm.trans (e ▸ hu))
  have geo (χ : Character N) (h : χ ∈ characters H) :
      ∑ k ∈ range f, (χ (a:ZMod N)/u)^k = if χ (a:ZMod N)=u then (f:ℂ) else 0 := by
    by_cases e : χ (a:ZMod N)=u
    · simp [e,un]
    have val := (VariableOrbitCMFourier.mem H χ).mp h (a^f) ((per _).mpr dvd_rfl)
    rw [ite_eq_right e,geom_sum_eq (by simpa [div_eq_one_iff_eq un] using e),
      div_pow,←map_pow,←Units.val_pow_eq_pow_val,val,hu]
    simp
  have tr : ∑ k ∈ range f, ∑ χ ∈ characters H, (χ (a:ZMod N)/u)^k = ((f*g:ℕ):ℂ) := by
    rw [sum_eq_single 0]
    · simp [size]
    · intro k hk nz
      have z : a^k ∉ H := fun t => Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero nz)
        (mem_range.mp hk) ((per k).mp t)
      simp_rw [div_pow,←map_pow,←Units.val_pow_eq_pow_val]
      rw [←sum_div,VariableOrbitCMFourier.vanish H z,zero_div]
    · simp [pos]
  rw [sum_comm,sum_congr rfl geo,←Finset.sum_filter,sum_const,nsmul_eq_mul] at tr
  have t' : ((characters H).filter (fun χ => χ (a:ZMod N)=u)).card*f=f*g := by exact_mod_cast tr
  exact Nat.eq_of_mul_eq_mul_right pos (t'.trans (mul_comm f g))

theorem product (T : ℂ) :
    (∏ χ ∈ characters H, (1-χ (a:ZMod N)*T)) = (1-T^f)^g := by
  let roots := nthRootsFinset f (1:ℂ)
  have covers (χ : Character N) (h : χ ∈ characters H) : χ (a:ZMod N) ∈ roots := by
    apply (mem_nthRootsFinset pos 1).mpr
    rw [←map_pow,←Units.val_pow_eq_pow_val]
    exact (VariableOrbitCMFourier.mem H χ).mp h _ ((per _).mpr dvd_rfl)
  rw [←prod_fiberwise_of_maps_to' covers (fun u : ℂ => 1-u*T)]
  have terms (u : ℂ) (hu : u ∈ roots) :
      (∏ _χ ∈ (characters H).filter (fun χ => χ (a:ZMod N)=u), (1-u*T))=(1-u*T)^g := by
    rw [prod_const,count H pos per size ((mem_nthRootsFinset pos 1).mp hu)]
  rw [prod_congr rfl terms,prod_pow]
  congr 1
  have prim := Complex.isPrimitiveRoot_exp f pos.ne'
  simpa only [one_pow] using (prim.pow_sub_pow_eq_prod_sub_mul (x:=1) (y:=T) pos).symm

#print axioms count
#print axioms product

end
end Proofs.Beal.VariableOrbitCMLocalProduct
