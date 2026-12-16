module

public import Proofs.Beal.VariableOrbitGaussOrbit
import Mathlib.Tactic

/-! # First order of the inverse Teichmüller Gauss sum

Subtract its value at one, which is zero. The remaining quotient by ξ−1
reduces to the trace moment ∑ x⁻¹ Tr(x) = −1.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussTrace
open VariableOrbitGaussTraceSum VariableOrbitGaussOrbit
open Finset
noncomputable section
set_option maxHeartbeats 850000

variable {q : ℕ} [hq : Fact q.Prime] {M R : Type*} [Field M] [CommRing R]

section
variable [Fintype M] [DecidableEq M] [Algebra (ZMod q) M]

private theorem line (j : ℕ) (hj : j<Module.finrank (ZMod q) M) :
    (∑ x : Mˣ, (x:M)⁻¹*(x:M)^(q^j))=if j=0 then -1 else 0 := by
  have e (x : Mˣ) : (x:M)⁻¹*(x:M)^(q^j)=(x:M)^(q^j-1) := by
    rw [mul_comm,←div_eq_mul_inv,div_eq_iff x.ne_zero,←pow_succ,
      Nat.sub_add_cancel (show 1≤q^j from pow_pos hq.out.pos _)]
  simp_rw [e]
  rw [FiniteField.sum_pow_units,Nat.card_eq_fintype_card.symm,
    Module.natCard_eq_pow_finrank (K:=ZMod q),Nat.card_zmod]
  by_cases z : j=0
  · simp [z]
  · have low := one_lt_pow₀ hq.out.one_lt z
    have hi := pow_lt_pow_right₀ hq.out.one_lt hj
    rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),ite_eq_right z]

theorem moment :
    (∑ x : Mˣ, (x:M)⁻¹*((Algebra.trace (ZMod q) M (x:M)).val:M)) = -1 := by
  have pos := Module.finrank_pos (R:=ZMod q) (M:=M)
  have eq (a : ZMod q) : (a.val:M)=algebraMap (ZMod q) M a := by
    rw [←map_natCast (algebraMap (ZMod q) M),ZMod.natCast_zmod_val]
  simp_rw [eq,FiniteField.algebraMap_trace_eq_sum_pow,Nat.card_zmod,mul_sum]
  rw [sum_comm]
  refine (sum_congr rfl (fun j hj => line j (mem_range.mp hj))).trans ?_
  simp [pos]
end

variable [Finite M] [Algebra (ZMod q) M] [IsDomain R]
    (l : M →* R) (r : R →+* M) (hr : ∀ x, r (l x)=x)
    (large : 2<Nat.card M)
include hr large

theorem zero :
    G q (fun x : Mˣ => l (x:M)⁻¹) (1:R) = 0 := by
  let _ := Fintype.ofFinite M
  have nc : χ l ≠ 1 := by
    simpa only [pow_one] using faithful l r hr 1 (by decide) (by omega)
  have et : ψ q M (one_pow q : (1:R)^q=1) = 1 := by
    ext x
    rw [VariableOrbitGaussTraceSum.apply,one_pow]
    rfl
  simp_rw [←value]
  rw [gauss (one_pow q : (1:R)^q=1),et,gaussSum_one_right nc]

theorem first {ξ : R} (hξ : r ξ=1) :
    ∃ u : R, r u = -1 ∧ G q (fun x : Mˣ => l (x:M)⁻¹) ξ=(ξ-1)*u := by
  classical
  let _ := Fintype.ofFinite M
  let n := fun x : Mˣ => (Algebra.trace (ZMod q) M (x:M)).val
  refine ⟨∑ x : Mˣ, l (x:M)⁻¹ * (∑ j ∈ range (n x), ξ^j),?_,?_⟩
  · simpa only [map_sum,map_mul,map_pow,hr,hξ,one_pow,sum_const,card_range,nsmul_eq_mul,
      mul_one,n] using (show (∑ x : Mˣ, (x:M)⁻¹*(n x:M)) = -1 from moment (q:=q))
  · have z := zero (q:=q) l r hr large
    rw [←sub_zero (G q _ ξ),←z,VariableOrbitGaussTraceSum.sum,
      VariableOrbitGaussTraceSum.sum,←sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun x _ => by rw [mul_left_comm (ξ-1),mul_geom_sum,one_pow,mul_sub]

#print axioms moment
#print axioms first
end
end Proofs.Beal.VariableOrbitGaussTrace
