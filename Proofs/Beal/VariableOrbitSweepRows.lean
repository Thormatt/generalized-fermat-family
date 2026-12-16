module

public import Proofs.Beal.VariableOrbitSweepPrefix
public import Proofs.Beal.VariableOrbitUniversalRows
import Mathlib.Tactic

/-! # Mixed character rows in primitive-generator order -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepRows
open VariableOrbitUniversalCut (label prime_ne)
open VariableOrbitCompositeProjection (row)
open VariableOrbitSweepPrefix (read)
set_option maxHeartbeats 1200000

def cut (p q a : ℕ) := ((q-p^(q-2)%q)*a)%q

def entry (p q g e i : ℕ) : ℕ :=
  (2*(p^e%q)*read q e (cut p q (g^i%p)))%q

noncomputable section
variable {p q g e t : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (ne : p≠q)
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ

include ne in
theorem position (a : ℕ) : cut p q a = (label p q a).val := by
  have w : (p:Q)^(q-2) = (p:Q)⁻¹ := by
    apply mul_left_cancel₀ (prime_ne ne)
    rw [mul_inv_cancel₀ (prime_ne ne),←pow_succ',
      show q-2+1=q-1 by have := hq.out.two_le;omega,ZMod.pow_card_sub_one_eq_one (prime_ne ne)]
  rw [cut,←ZMod.val_natCast,Nat.cast_mul,Nat.cast_sub (Nat.mod_lt _ hq.out.pos).le,
    ZMod.natCast_self,ZMod.natCast_mod,Nat.cast_pow,w,zero_sub,label]

theorem correct (u : U) (ug : (u:P)=g) (lo : 0<e) (hi : e<q-1)
    (ev : Even e) (et : e=q-1-t) (i : ℕ) :
    row ne t (u^i) ≡ entry p q g e i [MOD q] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have a : ((u^i:U):P).val = g^i%p := by
    rw [Units.val_pow_eq_pow_val,ug,←Nat.cast_pow,ZMod.val_natCast]
  rw [VariableOrbitUniversalRows.formula ne lo hi ev et,ev.neg_pow,a,entry,position ne,
    ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_mod,
    Nat.cast_pow,VariableOrbitSweepPrefix.cast e (ZMod.val_lt _)]
  rfl

#print axioms position
#print axioms correct

end
end Proofs.Beal.VariableOrbitSweepRows
