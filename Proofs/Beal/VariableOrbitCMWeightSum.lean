module

public import Proofs.Beal.VariableOrbitCMWeightIndex
public import Proofs.Beal.VariableOrbitCMTeich
public import Proofs.Beal.VariableOrbitCMBlock
import Mathlib.Tactic

/-! # A single sum modulo q squared for a lifted null character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMWeightSum
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open VariableAwayFields (Range)
open VariableOrbitCMKernel (kernel)
open VariableOrbitCMLine (zero)
open VariableOrbitCMLift (value red)
open VariableOrbitCMTeich (lift)
open VariableOrbitCMBlock (row)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "R" => ZMod (q^2)

/-- The natural representative modulo q² of the sign also reduces to that sign modulo q. -/
theorem entry (oq : Odd q) (x : (ZMod q)ˣ) (d : ℤ) (sg : d=1 ∨ d= -1)
    (n j : ℕ) (repr : (x:ZMod q) = (d:ZMod q) * (n:ZMod q)^j) :
    (lift q x : R) = (d:R) * (n:R)^(q*j) := by
  have low : (((d:R).val:ℕ):ZMod q) = (d:ZMod q) := by
    have eq := congrArg (red q) (ZMod.natCast_zmod_val (d:R))
    rwa [map_natCast,map_intCast] at eq
  have fixed : (d:R)^q = (d:R) := by
    rcases sg with rfl | rfl
    · rw [Int.cast_one, one_pow]
    · rw [Int.cast_neg,Int.cast_one,oq.neg_one_pow]
  have eq : (((x:ZMod q).val:ℕ):ZMod q) = (((d:R).val * n^j:ℕ):ZMod q) := by
    rw [ZMod.natCast_zmod_val,repr,Nat.cast_mul,Nat.cast_pow,low]
  rw [VariableOrbitCMTeich.formula,VariableOrbitCMTeich.power eq,
    Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val,mul_pow,fixed,←pow_mul,mul_comm j q]

variable (h : Range p q) (gcd : Nat.gcd (p-1) (q-1) = 2)
    (χ : (ZMod (p*q))ˣ →* (ZMod q)ˣ)
local notation "U" => (ZMod (p*q))ˣ

def total (j : ℕ) : R :=
  ∑ u : U, (row h u:R) * (legendreSym p ((u:ZMod (p*q)).val:ℤ) : R) *
    ((u:ZMod (p*q)).val:R)^(q*j)

theorem at_index (oq : Odd q) (j : ℕ) (repr : ∀ u : U, (χ u:ZMod q) =
    (legendreSym p ((u:ZMod (p*q)).val:ℤ) : ZMod q) *
      ((u:ZMod (p*q)).val:ZMod q)^j) :
    value (kernel h) ((lift q).comp χ) = total h j := by
  rw [VariableOrbitCMBlock.kernel_eq, value, total]
  refine Finset.sum_congr rfl ?_
  intro u _
  have nz : (((u:ZMod (p*q)).val:ℤ):ZMod p) ≠ 0 := by
    have ne := (ZMod.unitsMap (dvd_mul_right p q) u).ne_zero
    rwa [Int.cast_natCast, ← ZMod.cast_eq_val,← ZMod.unitsMap_val (dvd_mul_right p q)]
  rw [MonoidHom.comp_apply,entry oq _ _ (legendreSym.eq_one_or_neg_one p nz) _ j (repr u),mul_assoc]

include gcd in
theorem formula (oq : Odd q) (hz : zero (kernel h) χ) :
    ∃ j : ℕ, Even j ∧ j < q-1 ∧ value (kernel h) ((lift q).comp χ) = total h j := by
  obtain ⟨j,ev,lt,repr⟩ := VariableOrbitCMWeightIndex.index h gcd χ oq hz
  exact ⟨j,ev,lt,at_index h χ oq j repr⟩

#print axioms entry
#print axioms at_index
#print axioms formula

end
end Proofs.Beal.VariableOrbitCMWeightSum
