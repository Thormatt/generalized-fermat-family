module

public import Proofs.Beal.VariableOrbitShiftVanish
public import Proofs.Beal.VariableOrbitShiftNorm
public import Proofs.Beal.VariableOrbitShiftDescend
public import Proofs.Beal.VariableOrbitShiftPrimary
public import Proofs.Beal.VariableOrbitJacobiFamily
import Mathlib.Tactic

/-! # A single real row suffices for real primary virtual powers -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftPrimaryLaw
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableAwayFields
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitShiftPrimary (Primary)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "E" => CyclotomicField (p*q) ℚ
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

set_option maxHeartbeats 5200000
set_option maxRecDepth 9500

theorem primary (laws : Laws) {B : Type} [Field B] [NumberField B]
    [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    (h : VariableAwayFields.Range p q) (large : 2<q) (cop : (p:ZMod q)≠1)
    (dvd : row p q (q-1) ∣ VariableOrbitUniversalAlgebra.P p q) : Primary q B := by
  intro u hu r nr congr
  by_cases nu : u=0
  · exact ⟨0,by rw [nu,zero_pow hq.out.ne_zero]⟩
  have odd := hq.out.odd_of_ne_two large.ne'
  have cp : q.Coprime (p-1) := by
    refine hq.out.coprime_iff_not_dvd.mpr fun dv => cop ?_
    have z := (ZMod.natCast_eq_zero_iff (p-1) q).mpr dv
    rw [Nat.cast_sub hp.out.one_le,Nat.cast_one,sub_eq_zero] at z
    exact z
  let f := embed E (IsCyclotomicExtension.zeta_spec p ℚ B) (z_primitive E h)
  obtain ⟨w,hw⟩ := VariableOrbitJacobiFamily.root h
  have ord := (GaloisField.finrank q (VariableOrbitJacobiFamily.positive h).ne').symm
  exact VariableOrbitShiftDescend.descend f nu h odd
    (VariableOrbitShiftVanish.vanish E h hw f nu laws large odd cop cp dvd ord hu
      (VariableOrbitShiftNorm.locs E h hw odd cp f nu hu nr congr))

#print axioms primary

end
end Proofs.Beal.VariableOrbitShiftPrimaryLaw
