module

public import Proofs.Beal.VariableOrbitProjectWittDigit
import Mathlib.Tactic

/-! # Truncated reduction of a power ratio with unit denominator -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomScalar
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 180000

open VariableWitt VariableAmbient VariableIntegral VariableOrbitProjectOrder
open VariableOrbitProjectResidue (red red_z ker constant)
open VariableLocalMatrix (scalar nilpotent)

variable {q : ℕ} [hq : Fact q.Prime] {K : Type*} [Field K] [Finite K] [CharP K q]
local notation "O" => order q K
local notation "L" => T q K
local notation "ι" => algebraMap O L
local notation "r" => red q K
local notation "π₀" => reduce q K

/-- In characteristic q the nilpotent part of the truncated reduction
vanishes on raising to the qth power. -/
theorem power (z : O) : π₀ z ^ q = scalar q (r z ^ q) := by
  have dv : 1 - xiOrder q K ∣ z - zOrder q (r z) := by
    rw [←ker,map_sub,red_z,sub_self]
  obtain ⟨v,hv⟩ := dv
  have nil : (π₀ (1 - xiOrder q K)) ^ q = 0 := by
    rw [map_sub,map_one,reduce_xi,show 1 - (1 + VariableLocalMatrix.T q K) =
      -VariableLocalMatrix.T q K by abel]
    have h : VariableLocalMatrix.T q K ^ q = 0 :=
      pow_eq_zero_of_le (Nat.sub_le q 1) (nilpotent q K)
    rw [←neg_one_mul (VariableLocalMatrix.T q K),mul_pow,h,mul_zero]
  rw [map_pow,←sub_eq_zero,←sub_pow_char,←reduce_z,←map_sub,hv,map_mul,mul_pow,nil,zero_mul]

variable {x y : order q K}

theorem multiple (uy : r y ≠ 0) (pow : ∃ u : L, u^q = (x:L)/(y:L)) :
    ∃ a : K, π₀ x = scalar q a * π₀ y := by
  obtain ⟨u,hu⟩ := pow
  obtain ⟨w,rfl⟩ := VariableOrbitProjectWittDigit.unit uy
  change u^q = ι x / ι (w:O) at hu
  have ynz : ι (w:O) ≠ 0 := (w.isUnit.map ι).ne_zero
  have hi : IsIntegral O (u^q) := by
    rw [hu,div_eq_mul_inv,←map_units_inv ι w,←map_mul]
    exact isIntegral_algebraMap
  obtain ⟨v,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hq.out.pos hi
  have eq : v^q * (w:O) = x :=
    IsFractionRing.injective O L (by rw [map_mul,map_pow,hu,div_mul_cancel₀ _ ynz])
  exact ⟨r v ^ q,by rw [←eq,map_mul,map_pow,power]⟩

theorem cross (e : ∃ a : K, π₀ x = scalar q a * π₀ y) :
    scalar q (r y) * π₀ x = scalar q (r x) * π₀ y := by
  obtain ⟨a,ha⟩ := e
  have ra : constant q K (scalar q a) = a := PowerSeries.constantCoeff_C a
  have h : r x = a * r y := by
    change constant q K (π₀ x) = a * constant q K (π₀ y)
    rw [ha,map_mul,ra]
  rw [h,map_mul,ha]
  ac_rfl

theorem equation (uy : r y ≠ 0) (pow : ∃ u : L, u^q = (x:L)/(y:L)) :
    scalar q (r y) * π₀ x = scalar q (r x) * π₀ y :=
  cross (multiple uy pow)

#print axioms power
#print axioms multiple
#print axioms cross
#print axioms equation

end
end Proofs.Beal.VariableOrbitRoomScalar
