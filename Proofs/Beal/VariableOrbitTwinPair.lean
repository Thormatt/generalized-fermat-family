module

public import Proofs.Beal.VariableOrbitTwinSlope
public import Proofs.Beal.VariableOrbitTwinRank
public import Proofs.Beal.VariableOrbitTwinRead
public import Proofs.Beal.VariableOrbitRayOrbitSum
import Mathlib.Tactic

/-! # Inconsistent ratios in the two directions on the same real curve -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinPair
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitTwinPoles (V)
open VariableOrbitRayOrbitSum (phase)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
  {w : ZMod q} (hw : IsPrimitiveRoot w p) (big : 7 ≤ p) (two : (2:ZMod q)≠0)
local notation "U" => (ZMod p)ˣ

include hw big two

theorem incompatible (o : Bool) (d : ZMod q)
    (eq : ∀ u : U, V (!o) (phase w (u:ZMod p)) = d * V o (phase w (u:ZMod p))) :
    False := by
  have step (k : ℕ) (pos : 0 < k) (small : k < p) :
      V (!o) (w^k) = d * V o (w^k) := by
    have n : (k:ZMod p)≠0 := ZMod.val_pos.mp (by rw [ZMod.val_natCast_of_lt small];exact pos)
    simpa only [phase,Units.val_mk0,ZMod.val_natCast_of_lt small] using eq (Units.mk0 _ n)
  have a := step 1 (by decide) (by omega)
  have b := step 2 (by decide) (by omega)
  rw [pow_one] at a
  apply VariableOrbitTwinSlope.det hw big two
  cases o <;> simp only [Bool.not_true,Bool.not_false] at a b <;> rw [a,b] <;> ring

omit two in
theorem even_prime_impossible (e : q=2) : False := by
  have r := hw.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one (hw.ne_zero hp.out.ne_zero))
  have t := Nat.le_of_dvd (by omega : 0<q-1) r
  omega

#print axioms incompatible
#print axioms even_prime_impossible

end
end Proofs.Beal.VariableOrbitTwinPair
