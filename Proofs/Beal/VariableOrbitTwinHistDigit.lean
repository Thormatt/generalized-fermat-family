module

public import Proofs.Beal.VariableOrbitCyclicFold
import Mathlib.Tactic

/-! # Reading bounded digits from natural-number evaluations -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinHistDigit
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitCyclicPack (pack)
open VariableOrbitCyclicProduct (value)
variable {n b : ℕ}

theorem packed {f : ℕ → ℕ} (lim : ∀ i<n, f i < b) (i : ℕ) (hi : i<n) :
    pack b n f / b^i % b = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have first := lim 0 (by omega)
    have hb := Nat.zero_lt_of_lt first
    cases i with
    | zero =>
      rw [pack,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt first]
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,pack,Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt first,zero_add]
      exact ih (f:=fun j => f (j+1)) (fun j hj => lim _ (by omega)) i (by omega)

theorem formula [NeZero n] (b : ℕ) (f : ZMod n → ℕ) :
    value b f = pack b n (fun i => f i) := by
  rw [VariableOrbitCyclicPack.formula,VariableOrbitCyclicFold.coeffs]
  simp

theorem read [NeZero n] {f : ZMod n → ℕ} (lim : ∀ i, f i < b) (i : ZMod n) :
    value b f / b^i.val % b = f i := by
  rw [formula,packed (f:=fun j => f j) (fun j _ => lim _) i.val i.val_lt,
    ZMod.natCast_zmod_val]

#print axioms packed
#print axioms formula
#print axioms read

end
end Proofs.Beal.VariableOrbitTwinHistDigit
