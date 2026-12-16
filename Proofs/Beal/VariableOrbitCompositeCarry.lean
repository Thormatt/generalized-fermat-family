module

public import Proofs.Beal.VariableOrbitCompositeMixed
public import Proofs.Beal.VariableOrbitJacobiVanishing
public import Proofs.Beal.VariableOrbitCompositeOrbit
import Mathlib.Tactic

/-! # Vanishing of mixed Jacobi sums without a carry in the exponent sum -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeCarry
open NumberField VariableOrbitCompositeCharacter
open VariableOrbitCompositeOrbit (acts)
open VariableOrbitJacobiVanishing (below)
open VariableOrbitCompositeMixed
open VariableOrbitRaySlopeCharacter (aut)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {N ℓ : ℕ} [NeZero N] [Fact (1<N)] [hl : Fact ℓ.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]
    {z : K} {hz : IsPrimitiveRoot z N} {φ : 𝓞 K →+* ZMod ℓ}
    {χ : MulChar (ZMod ℓ) (𝓞 K)}
local notation "U" => (ZMod N)ˣ

theorem residue (hφ : IsPrimitiveRoot (φ hz.toInteger) N) (fit : Fits hz φ χ)
    (i : (ZMod N)ˣ) (x : ZMod ℓ) :
    φ (RingOfIntegers.mapRingEquiv (aut K i) (χ x)) =
      x^(((ℓ-1)/N)*(i : ZMod N).val) := by
  by_cases nx : x = 0
  · have d : 0 < (ℓ-1)/N :=
      Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hl.out.one_lt) (divides hφ)) (NeZero.pos N)
    have v : (i : ZMod N).val ≠ 0 := (ZMod.val_ne_zero _).mpr i.ne_zero
    rw [nx,χ.map_zero,map_zero,map_zero,zero_pow (mul_ne_zero d.ne' v)]
  obtain ⟨n,e,r⟩ := fit (Units.mk0 x nx)
  change χ x = hz.toInteger^n at e
  change φ (χ x) = x^((ℓ-1)/N) at r
  rw [pow_mul,←r,e,map_pow,acts,map_pow,map_pow,pow_right_comm,map_pow]

theorem rotated (fit : Fits hz φ χ) (k : U) (x : ZMod ℓ) :
    twist χ k x = RingOfIntegers.mapRingEquiv (aut K k) (χ x) := by
  by_cases nx : x=0
  · rw [nx,(twist χ k).map_zero,χ.map_zero,map_zero]
  obtain ⟨n,e,_⟩ := fit (Units.mk0 x nx)
  change χ x = hz.toInteger^n at e
  rw [twist,MulChar.pow_apply' χ ((ZMod.val_ne_zero _).mpr k.ne_zero),e,
    map_pow,acts,pow_right_comm]

theorem mixed_residue (hφ : IsPrimitiveRoot (φ hz.toInteger) N) (fit : Fits hz φ χ)
    (k i : U) (x : ZMod ℓ) :
    φ (RingOfIntegers.mapRingEquiv (aut K i) (twist χ k x)) =
      x^(((ℓ-1)/N)*((k*i:U):ZMod N).val) := by
  rw [rotated fit,←residue hφ fit,mul_comm k i,map_mul]
  rfl

theorem vanishes (hφ : IsPrimitiveRoot (φ hz.toInteger) N) (fit : Fits hz φ χ)
    (k i : U) (small : i ∈ lower k) :
    φ (RingOfIntegers.mapRingEquiv (aut K i) (jacobiSum χ (twist χ k)))=0 := by
  have dv := divides hφ
  have d : 0<(ℓ-1)/N :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hl.out.one_lt) dv) (NeZero.pos N)
  simp only [jacobiSum,map_sum,map_mul,residue hφ fit,mixed_residue hφ fit]
  apply below
  rw [←Nat.mul_add]
  exact (Nat.mul_lt_mul_of_pos_left ((mem k i).mp small) d).trans_eq (Nat.div_mul_cancel dv)

#print axioms residue
#print axioms rotated
#print axioms mixed_residue
#print axioms vanishes
end
end Proofs.Beal.VariableOrbitCompositeCarry
