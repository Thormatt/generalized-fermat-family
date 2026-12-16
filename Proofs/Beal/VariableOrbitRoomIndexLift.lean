module

public import Proofs.Beal.VariableOrbitRoomTeichPower
public import Proofs.Beal.VariableOrbitCMWeightIndex
public import Proofs.Beal.VariableOrbitCMBlock
import Mathlib.Tactic

/-! # Lifting the sign and even power formula to every precision -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomIndexLift
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableAwayFields (Range)
open VariableOrbitCMKernel (kernel)
open VariableOrbitCMBlock (row)
open VariableOrbitRoomTeichPower (red lift value raw)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
local notation "U" => (ZMod (p*q))ˣ
variable (h : Range p q) (m : ℕ)
local notation "R" => ZMod (q^(m+1))

def total (j : ℕ) : R :=
  ∑ u : U, (row h u:R) * (legendreSym p ((u:ZMod (p*q)).val:ℤ) : R) *
    ((u:ZMod (p*q)).val:R)^(q^m*j)

theorem entry (oq : Odd q) (x : (ZMod q)ˣ) (d : ℤ) (sg : d=1 ∨ d= -1)
    (n j : ℕ) (repr : (x:ZMod q) = (d:ZMod q) * (n:ZMod q)^j) :
    (lift q m x : R) = (d:R) * (n:R)^(q^m*j) := by
  have low : (((d:R).val:ℕ):ZMod q) = (d:ZMod q) := by
    have eq := congrArg (red q m) (ZMod.natCast_zmod_val (d:R))
    rwa [map_natCast,map_intCast] at eq
  have fixed : (d:R)^(q^m) = (d:R) := by
    rcases sg with rfl | rfl
    · rw [Int.cast_one, one_pow]
    · rw [Int.cast_neg,Int.cast_one,(show Odd (q^m) from oq.pow).neg_one_pow]
  have eq : (((x:ZMod q).val:ℕ):ZMod q) = (((d:R).val * n^j:ℕ):ZMod q) := by
    rw [ZMod.natCast_zmod_val,repr,Nat.cast_mul,Nat.cast_pow,low]
  rw [VariableOrbitRoomTeichPower.formula, VariableOrbitRoomTeichPower.power m eq,
    Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val,mul_pow,fixed,←pow_mul,mul_comm j]

theorem at_index (χ : U →* (ZMod q)ˣ) (oq : Odd q) (j : ℕ)
    (repr : ∀ u : U, (χ u:ZMod q) =
      (legendreSym p ((u:ZMod (p*q)).val:ℤ) : ZMod q) *
        ((u:ZMod (p*q)).val:ZMod q)^j) :
    value m (kernel h) χ = total h m j := by
  rw [VariableOrbitCMBlock.kernel_eq, value, raw, total]
  refine Finset.sum_congr rfl ?_
  intro u _
  have nz : (((u:ZMod (p*q)).val:ℤ):ZMod p) ≠ 0 := by
    have ne := (ZMod.unitsMap (dvd_mul_right p q) u).ne_zero
    rwa [Int.cast_natCast, ← ZMod.cast_eq_val,← ZMod.unitsMap_val (dvd_mul_right p q)]
  rw [MonoidHom.comp_apply, entry m oq _ _ (legendreSym.eq_one_or_neg_one p nz) _ j (repr u),
    mul_assoc]

#print axioms entry
#print axioms at_index

end
end Proofs.Beal.VariableOrbitRoomIndexLift
