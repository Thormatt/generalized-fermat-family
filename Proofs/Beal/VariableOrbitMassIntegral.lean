module

public import Proofs.Beal.VariableOrbitBridgeHeight
public import Proofs.Beal.VariableOrbitBernoulliRows
import Mathlib.Tactic

/-! # Common integral lifts of divided Bernoulli rows -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassIntegral
noncomputable section
set_option maxHeartbeats 1200000

open Finset Polynomial
open VariableOrbitBridgeHeight (scale height)
open VariableOrbitBernoulliRows (form)
open VariableOrbitBernoulliRational (entry)

def lifted (p n a : ℕ) : ℤ := ((scale p n:ℚ) * entry p n a).num

variable {p n L : ℕ} [NeZero p]

theorem estimate (hn : 0<n) (large : max p n ≤ L) {a : ℕ} (ha : a ≤ p) :
    (lifted p n a:ℚ) = scale p n * entry p n a ∧ (lifted p n a).natAbs ≤ L^(4*n) := by
  obtain ⟨w,e,b⟩ := height (NeZero.pos p) hn (max_le_iff.mp large).1
    (max_le_iff.mp large).2 ha
  have h : lifted p n a = w := by rw [lifted,←e]; simp
  rw [h]
  exact ⟨e,b⟩

def F (g : (ZMod p)ˣ) (n : ℕ) : ℤ[X] :=
  ∑ i ∈ range (p-1), C (lifted p n ((g^i : (ZMod p)ˣ) : ZMod p).val) * X^i

theorem rational (g : (ZMod p)ˣ) (hn : 0<n) :
    (F g n).map (Int.castRingHom ℚ) = C (scale p n : ℚ) * form g n := by
  rw [F,form,Polynomial.map_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,Int.coe_castRingHom]
  rw [(estimate (p:=p) hn le_rfl (ZMod.val_lt ((g^i : (ZMod p)ˣ) : ZMod p)).le).1,
    map_mul, mul_assoc]

#print axioms estimate
#print axioms rational

end
end Proofs.Beal.VariableOrbitMassIntegral
