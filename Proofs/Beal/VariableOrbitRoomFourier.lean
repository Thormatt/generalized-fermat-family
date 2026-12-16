module

public import Proofs.Beal.VariableOrbitRoomEuler
import Mathlib.Tactic

/-! # One logarithmic derivative by cyclic correlation over the residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomFourier
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitJacobi (J shift map_J)
open VariableOrbitRoomJacobi (Table)
open VariableOrbitRoomDigit (D Digit)
open VariableOrbitRoomInverse (W)
open VariableOrbitRoomEuler (weight)
open VariableLocalMatrix (reduce scalar Truncated)
open PowerSeries
open scoped PowerSeries

variable {K : Type*} [Field K] {N q ℓ : ℕ} [NeZero N]

def corr (c : ZMod N → ℕ) (d : ZMod N) : ℕ := ∑ i, weight c (d+i) * c i

theorem shifted {R : Type*} [CommRing R] (c : ZMod N → ℕ)
    {z v : R} (hz : z^N=1) (inv : z*v=1) :
    J (weight c) z * J c v = J (corr c) z := by
  unfold J
  rw [shift hz inv]
  simp only [corr,Nat.cast_sum,Nat.cast_mul]

def moment (c : ZMod N → ℕ) (ℓ n : ℕ) (u : K) : K :=
  (ℓ:K)⁻¹ * ∑ i : ZMod N, (corr c i:K)*(i.val:K)^n*u^i.val

variable [Fact ℓ.Prime] (t : Table N q ℓ) [Fact q.Prime] [CharP K q]
local notation "π₀" => reduce q K

omit [Fact q.Prime] [CharP K q] in
theorem regular {u : K} (hu : u^N=1) (h0 : u ≠ 0) (h1 : u ≠ 1) (hl : (ℓ:K) ≠ 0)
    (b : ℕ) : constantCoeff (J t.coeff (W u b)) ≠ 0 := by
  rw [map_J,VariableOrbitRoomInverse.coeff]
  have eq := VariableOrbitRoomInverse.pair t hu (mul_inv_cancel₀ h0)
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h1))
  exact left_ne_zero_of_mul (eq.symm ▸ hl : J t.coeff u * J t.coeff u⁻¹ ≠ 0)

theorem fourier {u : K} (hu : u^N=1) (h0 : u ≠ 0) (h1 : u ≠ 1)
    (hl : (ℓ:K) ≠ 0) (dv : q ∣ N) (b n : ℕ) :
    Digit q n (J t.coeff (W u b)) ((b:K)^(n+1) * moment t.coeff ℓ n u) := by
  refine ⟨regular t hu h0 h1 hl b,C ((b:K) * (ℓ:K)⁻¹) * J (corr t.coeff) (W u b),?_,?_⟩
  · let z := π₀ (W u b)
    let v := π₀ (W u⁻¹ ((q-1)*b))
    have hz : z^N = 1 := VariableOrbitRoomInverse.order hu dv b
    have inv : z*v=1 := VariableOrbitRoomInverse.inverse h0 b
    have pair : J t.coeff z * J t.coeff v = (ℓ:Truncated q K) :=
      VariableOrbitRoomInverse.pair t hz inv (VariableOrbitRoomInverse.unit h1 b)
    have eu : (ℓ:Truncated q K) * scalar q (ℓ:K)⁻¹ = 1 := by
      rw [←map_natCast (scalar q : K →+* Truncated q K),←map_mul,mul_inv_cancel₀ hl,map_one]
    rw [VariableOrbitRoomEuler.derivative_J,map_mul,map_J,map_J,map_mul,map_J]
    change scalar q (b:K) * J (weight t.coeff) z =
      J t.coeff z * (scalar q ((b:K) * (ℓ:K)⁻¹) * J (corr t.coeff) z)
    rw [map_mul,←shifted t.coeff hz inv]
    calc
      _ = scalar q (b:K) * J (weight t.coeff) z *
          ((ℓ:Truncated q K) * scalar q (ℓ:K)⁻¹) := by rw [eu,mul_one]
      _ = _ := by rw [←pair]; ring
  · rw [VariableOrbitRoomDigit.scale,VariableOrbitRoomEuler.evaluate,moment,pow_succ]
    ring

#print axioms shifted
#print axioms fourier

end
end Proofs.Beal.VariableOrbitRoomFourier
