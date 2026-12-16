module

public import Proofs.Beal.VariableOrbitRoomJacobi
public import Proofs.Beal.VariableLocalMatrix
import Mathlib.Tactic

/-! # An inverse for a Jacobi sum over truncated series -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomInverse
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitJacobi (J shift)
open VariableOrbitRoomJacobi (Table)
open VariableLocalMatrix (reduce T nilpotent)
open PowerSeries
open scoped PowerSeries

variable {R : Type*} [CommRing R] {N q ℓ : ℕ} [NeZero N]

theorem zero (hN : 1<N) {z : R} (hz : z^N=1) (unit : IsUnit (z-1)) :
    ∑ d : ZMod N, z^d.val = 0 := by
  have he : (∑ d : ZMod N, z^d.val) * z = ∑ d : ZMod N, z^d.val := by
    rw [Finset.sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun i => z^i.val))
    have e : (1:ZMod N).val = 1 := by simpa using ZMod.val_natCast_of_lt hN
    simp only [Equiv.coe_addRight,ZMod.val_add,←pow_eq_pow_mod _ hz,e,pow_succ]
  apply unit.mul_right_cancel
  rw [mul_sub,mul_one,he,sub_self,zero_mul]

variable [Fact ℓ.Prime] (t : Table N q ℓ)

theorem pair {z v : R} (hz : z^N=1) (hv : z*v=1) (unit : IsUnit (z-1)) :
    J t.coeff z * J t.coeff v = (ℓ:R) := by
  unfold J
  rw [shift hz hv]
  have hN := t.large
  simp only [←Nat.cast_mul,←Nat.cast_sum,t.correlation,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,
    add_mul,Finset.sum_add_distrib,←Finset.mul_sum,zero (by omega : 1<N) hz unit,mul_zero,zero_add]
  simp

variable {K : Type*} [Field K] [Fact q.Prime] [CharP K q]

def W (u : K) (b : ℕ) := C u * (1+X)^b

theorem coeff (u : K) (b : ℕ) : constantCoeff (W u b) = u := by simp [W]

theorem reduction (q : ℕ) (u : K) (b : ℕ) :
    reduce q K (W u b) = VariableLocalMatrix.scalar q u * (1+T q K)^b := by
  simp only [W,map_mul,map_pow,map_add,map_one]; rfl

theorem nil : (1+T q K)^q = 1 := by
  rw [add_pow_char,one_pow,pow_eq_zero_of_le (Nat.sub_le q 1) (nilpotent q K),add_zero]

theorem inverse {u : K} (hu : u ≠ 0) (b : ℕ) :
    reduce q K (W u b) * reduce q K (W u⁻¹ ((q-1)*b)) = 1 := by
  rw [reduction,reduction,mul_mul_mul_comm,←map_mul,mul_inv_cancel₀ hu,map_one,one_mul,
    ←pow_add,←one_add_mul,show 1+(q-1)=q by have := (Fact.out : q.Prime).pos;omega,
    pow_mul,nil,one_pow]

omit [NeZero N] in
theorem order {u : K} (hu : u^N=1) (div : q ∣ N) (b : ℕ) :
    reduce q K (W u b) ^ N = 1 := by
  rw [reduction,mul_pow,←map_pow,hu,map_one,one_mul,←pow_mul]
  obtain ⟨c,hc⟩ := div
  rw [hc, mul_left_comm b,pow_mul,nil,one_pow]

omit [Fact q.Prime] [CharP K q] in
theorem unit {u : K} (hu : u ≠ 1) (b : ℕ) : IsUnit (reduce q K (W u b) - 1) := by
  rw [←map_one (reduce q K),←map_sub]
  apply IsUnit.map
  rw [PowerSeries.isUnit_iff_constantCoeff,map_sub,coeff,map_one]
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hu)

theorem product {u : K} (hu : u^N=1) (h0 : u ≠ 0) (h1 : u ≠ 1) (div : q ∣ N) (b : ℕ) :
    reduce q K (J t.coeff (W u b)) *
    reduce q K (J t.coeff (W u⁻¹ ((q-1)*b))) = (ℓ:VariableLocalMatrix.Truncated q K) := by
  rw [VariableOrbitJacobi.map_J,VariableOrbitJacobi.map_J]
  exact pair t (order hu div b) (inverse h0 b) (unit h1 b)

#print axioms pair
#print axioms product

end
end Proofs.Beal.VariableOrbitRoomInverse
