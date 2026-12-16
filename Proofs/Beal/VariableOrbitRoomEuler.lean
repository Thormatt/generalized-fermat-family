module

public import Proofs.Beal.VariableOrbitRoomInverse
public import Proofs.Beal.VariableOrbitRoomDigit
import Mathlib.Tactic

/-! # Euler derivatives on the cyclotomic parameter -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomEuler
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitJacobi (J)
open VariableOrbitRoomInverse (W)
open VariableOrbitRoomDigit (D value)
open PowerSeries
open scoped PowerSeries

variable {K : Type*} [Field K] {N : ℕ} [NeZero N]

theorem power (u : K) (b a : ℕ) : (W u b)^a = W (u^a) (b*a) := by
  rw [W,mul_pow,←map_pow,←pow_mul,W]

theorem euler (u : K) (b : ℕ) : D (W u b) = C (b:K) * W u b := by
  cases b with
  | zero => simp [W,D]
  | succ b =>
    have d : D (1+X : K⟦X⟧) = 1+X := by simp [D]
    have h : D ((1+X:K⟦X⟧)^(b+1)) =
        ((b+1:ℕ):K⟦X⟧)*(1+X)^b*D (1+X) := by
      rw [D,derivative_pow,D,Nat.add_sub_cancel]
      ring
    rw [W,VariableOrbitRoomDigit.mul,show D (C u) = 0 by simp [D],zero_mul,zero_add,
      h,d,map_natCast,pow_succ (1+X)]
    ring

theorem iterate (u : K) (b n : ℕ) : value n (W u b) = (b:K)^n * u := by
  induction n with
  | zero => simp [value,VariableOrbitRoomInverse.coeff]
  | succ n ih =>
    rw [value,euler,VariableOrbitRoomDigit.scale,ih,pow_succ']
    ring

def weight (c : ZMod N → ℕ) (i : ZMod N) := c i * i.val

theorem derivative_J (c : ZMod N → ℕ) (u : K) (b : ℕ) :
    D (J c (W u b)) = C (b:K) * J (weight c) (W u b) := by
  unfold J
  rw [show ∀ f : ZMod N → K⟦X⟧, D (∑ i, f i) = ∑ i, D (f i) from
    fun f => by simp only [D,map_sum,Finset.mul_sum],Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : D (c i:K⟦X⟧) = 0 := by rw [←map_natCast (C : K →+* K⟦X⟧)]; simp [D]
  rw [power,VariableOrbitRoomDigit.mul,h,zero_mul,zero_add,euler,
    map_natCast,map_natCast,weight,Nat.cast_mul,Nat.cast_mul]
  ring

theorem evaluate (c : ZMod N → ℕ) (u : K) (b n : ℕ) :
    value n (J c (W u b)) =
    (b:K)^n * ∑ i : ZMod N, (c i:K)*(i.val:K)^n*u^i.val := by
  rw [J,VariableOrbitRoomDigit.sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [power,←map_natCast (C : K →+* K⟦X⟧),VariableOrbitRoomDigit.scale,
    iterate,Nat.cast_mul,mul_pow]
  ring

#print axioms derivative_J
#print axioms evaluate

end
end Proofs.Beal.VariableOrbitRoomEuler
