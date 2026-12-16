module

public import Proofs.Beal.VariableOrbitTwinHistLog
public import Proofs.Beal.VariableOrbitCyclicProduct
import Mathlib.Tactic

/-! # Packing all Jacobi counts in a single natural number -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinHistPack
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Finset
open VariableOrbitRoomLog (exponent hist)
open VariableOrbitCyclicProduct (value)
open VariableOrbitTwinHistLog (check)

def word (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => word b f n + b^(f n)

theorem word_eq (b n : ℕ) (f : ℕ → ℕ) :
    word b f n = ∑ j ∈ range n, b^(f j) := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [word,ih,sum_range_succ]

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime]

theorem slots (g : ZMod ℓ → ℕ) :
    (∑ x ∈ (univ \ {0,1} : Finset (ZMod ℓ)), g x) =
      ∑ j ∈ range (ℓ-2), g ((j+2 : ℕ):ZMod ℓ) := by
  symm
  apply sum_bij (fun (j : ℕ) _ => ((j+2 : ℕ):ZMod ℓ))
  · intro j hj
    have lt := mem_range.mp hj
    have val := ZMod.val_natCast_of_lt (show j+2<ℓ by omega)
    simp only [mem_sdiff, mem_univ, mem_insert,mem_singleton,true_and]
    rintro (h|h)
    · rw [h,ZMod.val_zero] at val
      omega
    · rw [h,ZMod.val_one] at val
      omega
  · intro i hi j hj eq
    rw [mem_range] at hi hj
    have e := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (show i+2<ℓ by omega),
      ZMod.val_natCast_of_lt (show j+2<ℓ by omega)] at e
    omega
  · intro x hx
    have ne : x≠0 ∧ x≠1 := by simpa using hx
    have a := (ZMod.val_ne_zero _).mpr ne.1
    have b : x.val≠1 := by
      intro one
      exact ne.2 (ZMod.val_injective ℓ (one.trans (ZMod.val_one ℓ).symm))
    have c := x.val_lt
    exact ⟨x.val-2,mem_range.mpr (by omega),by
      rw [Nat.sub_add_cancel (show 2≤x.val by omega),ZMod.natCast_zmod_val]⟩
  · intros; rfl

theorem bound {r : ZMod ℓ} (hr : IsPrimitiveRoot r N) (k : (ZMod N)ˣ) (i : ZMod N) :
    hist hr k i ≤ ℓ-2 := by
  rw [hist,slots]
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℕ)) ?_) (by simp)
  intro j _
  split <;> simp

theorem packed {r : ℕ} (hr : IsPrimitiveRoot (r:ZMod ℓ) N)
    (k : (ZMod N)ˣ) {f : ℕ → ℕ}
    (ok : check N ℓ r (k:ZMod N).val f (ℓ-2)) (b : ℕ) :
    value b (hist hr k) = word b f (ℓ-2) := by
  rw [value,word_eq]
  simp only [Nat.cast_id, hist,sum_mul]
  rw [sum_comm]
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [slots]
  exact sum_congr rfl fun j hj => congrArg (fun i : ℕ => b^i)
    (VariableOrbitTwinHistLog.read hr k ok (mem_range.mp hj))

#print axioms word_eq
#print axioms slots
#print axioms bound
#print axioms packed

end
end Proofs.Beal.VariableOrbitTwinHistPack
