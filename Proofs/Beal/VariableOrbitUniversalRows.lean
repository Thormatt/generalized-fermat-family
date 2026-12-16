module

public import Proofs.Beal.VariableOrbitUniversalCut
public import Proofs.Beal.VariableOrbitProgressionSum
import Mathlib.Tactic

/-! # Two power sums for every mixed Jacobi row -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalRows
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitUniversalCut
open VariableOrbitCompositeProjection (pair row)
open VariableOrbitCompositeMixed (lower)
open VariableOrbitProgressionSum (one opposite constant)
variable {p q e t : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ
local notation "Q" => ZMod q

def partialSum (q e n : ℕ) : ZMod q := ∑ k ∈ Ico 1 (n+1), (k:ZMod q)^e

theorem formula (ne : p≠q) (lo : 0<e) (hi : e<q-1)
    (ev : Even e) (et : e=q-1-t) (a : U) :
    (row ne t a : Q) = 2*(-(p:Q))^e*partialSum q e (label p q (a:ZMod p).val).val := by
  have pv (b : V) : (((((b⁻¹:V):Q)^t).val):Q)=(b:Q)^e := by
    rw [VariableOrbitCompositeNatural.power (show t≤q-1 by omega),ZMod.natCast_mod,
      Nat.cast_pow,ZMod.natCast_zmod_val,et]
  simp only [row,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,pv]
  rw [←Equiv.sum_comp (Equiv.mulLeft (scale ne)) (fun b : V =>
    if pair ne (a,b) ∈ lower (pair ne (1,-1)) then (b:Q)^e else 0)]
  simp only [show ∀ x : V, Equiv.mulLeft (scale ne) x = scale ne*x from fun _ => rfl,Units.val_mul,show (scale ne:Q)= -(p:Q) from rfl,mul_pow,
    ←mul_ite_zero,←mul_sum]
  rw [show (2:Q)*(-(p:Q))^e*partialSum q e (label p q (a:ZMod p).val).val =
      (-(p:Q))^e*(partialSum q e (label p q (a:ZMod p).val).val+partialSum q e (label p q (a:ZMod p).val).val) by ring]
  apply congrArg ((-(p:Q))^e*·)
  simp only [VariableOrbitUniversalCut.split ne,sum_sub_distrib,sum_add_distrib,
    one (label p q (a:ZMod p).val).val_lt,opposite (label p q (a:ZMod p).val).val_lt ev,constant _ lo hi,sub_zero,partialSum]

#print axioms formula

end
end Proofs.Beal.VariableOrbitUniversalRows
