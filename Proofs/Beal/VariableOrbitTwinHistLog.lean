module

public import Proofs.Beal.VariableOrbitRoomLog
import Mathlib.Tactic

/-! # Checking a Jacobi exponent by one power congruence -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinHistLog
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitRoomLog (exponent spec)
variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime]

/-- The slot indexed by j records the exponent at x=j+2. -/
def entry (N ℓ r k j i : ℕ) : Bool :=
  i < N && r^i % ℓ == ((j+2)^((ℓ-1)/N) * (ℓ-(j+1))^(((ℓ-1)/N)*k))%ℓ

def check (N ℓ r k : ℕ) (f : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => entry N ℓ r k j (f j) && check N ℓ r k f j

theorem each {N ℓ r k m j : ℕ} {f : ℕ → ℕ}
    (ok : check N ℓ r k f m) (lt : j<m) : entry N ℓ r k j (f j) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [check,Bool.and_eq_true] at ok
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|e
    · exact ok.1
    exact ih ok.2 e

theorem read {r : ℕ} (hr : IsPrimitiveRoot (r:ZMod ℓ) N)
    (k : (ZMod N)ˣ) {f : ℕ → ℕ}
    (ok : check N ℓ r (k:ZMod N).val f (ℓ-2)) {j : ℕ} (lt : j<ℓ-2) :
    (exponent hr k ((j+2:ℕ):ZMod ℓ)).val = f j := by
  have test := each ok lt
  rw [entry,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  obtain ⟨small,eq⟩ := test
  have cast := (ZMod.natCast_eq_natCast_iff (r^(f j))
    ((j+2)^((ℓ-1)/N) * (ℓ-(j+1))^(((ℓ-1)/N)*(k:ZMod N).val)) ℓ).mpr eq
  let x : ZMod ℓ := ((j+2:ℕ):ZMod ℓ)
  have nx : x≠0 := (ZMod.val_ne_zero _).mp (by
    unfold x
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega)
  have ny : 1-x≠0 := sub_ne_zero.mpr (by
    intro h
    have he := congrArg ZMod.val h
    unfold x at he
    rw [ZMod.val_one,ZMod.val_natCast_of_lt (by omega)] at he
    omega)
  have neg : ((ℓ-(j+1):ℕ):ZMod ℓ) = 1-x := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self]
    unfold x
    push_cast
    ring
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,neg,pow_mul (1-x)] at cast
  refine hr.pow_inj (ZMod.val_lt _) small ?_
  rw [exponent,ZMod.val_add,←pow_eq_pow_mod _ hr.pow_eq_one,pow_add,spec hr _ nx,
    ZMod.val_mul,←pow_eq_pow_mod _ hr.pow_eq_one,Nat.mul_comm (k:ZMod N).val,
    pow_mul,spec hr _ ny]
  exact cast.symm

#print axioms read

end
end Proofs.Beal.VariableOrbitTwinHistLog
