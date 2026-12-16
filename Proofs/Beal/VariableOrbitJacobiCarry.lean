module

public import Proofs.Beal.VariableOrbitJacobiMixed
public import Proofs.Beal.VariableOrbitJacobiVanishing
import Mathlib.Tactic

/-! # Vanishing of mixed Jacobi sums without a carry in the exponent sum -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiCarry
open NumberField VariableOrbitJacobiCharacter VariableOrbitJacobiVanishing
open VariableOrbitJacobiMixed
open VariableOrbitRaySlopeCharacter (aut)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p ℓ : ℕ} [hp : Fact p.Prime] [hl : Fact ℓ.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} {hz : IsPrimitiveRoot z p} {φ : 𝓞 K →+* ZMod ℓ}
    {χ : MulChar (ZMod ℓ) (𝓞 K)}
local notation "U" => (ZMod p)ˣ

theorem rotated (fit : Fits hz φ χ) (k : U) (x : ZMod ℓ) :
    twist χ k x = RingOfIntegers.mapRingEquiv (aut K k) (χ x) := by
  by_cases nx : x=0
  · rw [nx,(twist χ k).map_zero,χ.map_zero,map_zero]
  obtain ⟨n,e,_⟩ := fit (Units.mk0 x nx)
  change χ x = hz.toInteger^n at e
  rw [twist,MulChar.pow_apply' χ ((ZMod.val_ne_zero _).mpr k.ne_zero),e,
    map_pow,acts,pow_right_comm]

theorem mixed_residue (hφ : IsPrimitiveRoot (φ hz.toInteger) p) (fit : Fits hz φ χ)
    (k i : U) (x : ZMod ℓ) :
    φ (RingOfIntegers.mapRingEquiv (aut K i) (twist χ k x)) =
      x^(((ℓ-1)/p)*((k*i:U):ZMod p).val) := by
  rw [rotated fit,←residue hφ fit,mul_comm k i,map_mul]
  rfl

theorem vanishes (hφ : IsPrimitiveRoot (φ hz.toInteger) p) (fit : Fits hz φ χ)
    (k i : U) (small : i ∈ lower k) :
    φ (RingOfIntegers.mapRingEquiv (aut K i) (jacobiSum χ (twist χ k)))=0 := by
  have dv := divides hφ
  have d : 0<(ℓ-1)/p :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hl.out.one_lt) dv) hp.out.pos
  simp only [jacobiSum,map_sum,map_mul,residue hφ fit,mixed_residue hφ fit]
  apply below
  rw [←Nat.mul_add]
  exact (Nat.mul_lt_mul_of_pos_left ((mem k i).mp small) d).trans_eq (Nat.div_mul_cancel dv)

#print axioms rotated
#print axioms mixed_residue
#print axioms vanishes
end
end Proofs.Beal.VariableOrbitJacobiCarry
