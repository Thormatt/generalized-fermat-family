module

public import Proofs.Beal.VariableOrbitFlatLayers
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic

/-! # A first nonzero digit at depth q minus one survives in local power classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectDigit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {R K : Type*} [CommRing R] [Field K]
    {π x y u : R} {q : ℕ} [hp : Fact q.Prime]
    {red : R →+* K} [CharP K q]

theorem principal (ram : π^(q-1) ∣ (q:R)) (h : π ∣ x-1) : π^q ∣ x^q-1 := by
  have eq := VariableOrbitFlatLayers.expansion q (x-1) 1
  rw [sub_add_cancel,one_pow] at eq
  have dv : π^q ∣ (q:R)*(x-1) := by
    simpa only [←pow_succ,Nat.sub_add_cancel hp.out.pos] using mul_dvd_mul ram h
  rw [eq,add_sub_right_comm,add_sub_cancel_right]
  exact dvd_add (pow_dvd_pow_of_dvd h q) (dvd_mul_of_dvd_left dv _)

theorem necessary (ker : ∀ a, red a=0 ↔ π ∣ a) (ram : π^(q-1) ∣ (q:R))
    (unit : red y≠0) (same : red x=red y) (e : u^q*y=x) : π^q ∣ x-y := by
  have v : red u ^ q=1 := by
    apply mul_right_cancel₀ unit
    rw [one_mul,←map_pow,←map_mul,e,same]
  have h : π ∣ u-1 := by
    rw [←ker,map_sub]
    by_contra hn
    apply pow_ne_zero q hn
    rw [sub_pow_char,v,map_one,one_pow,sub_self]
  rw [←e,←sub_one_mul]
  exact dvd_mul_of_dvd_left (principal ram h) _

variable [IsDomain R]

theorem detect (ker : ∀ a, red a=0 ↔ π ∣ a) (ram : π^(q-1) ∣ (q:R)) (nz : π≠0)
    (unit : red y≠0) {a : R} (digit : x-y=π^(q-1)*a) (live : red a≠0) :
    ¬ ∃ u : R, u^q*y=x := by
  rintro ⟨u,h⟩
  have same : red x=red y := by
    rw [←sub_eq_zero,←map_sub,ker,digit]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.sub_pos_of_lt hp.out.one_lt).ne') _
  have d := necessary ker ram unit same h
  rw [digit,show π^q=π^(q-1)*π by rw [←pow_succ,Nat.sub_add_cancel hp.out.pos]] at d
  exact live ((ker _).mpr ((mul_dvd_mul_iff_left (pow_ne_zero _ nz)).mp d))

variable [IsIntegrallyClosed R] {L : Type*} [Field L] [Algebra R L] [IsFractionRing R L]
local notation "ι" => algebraMap R L

theorem field (ker : ∀ a, red a=0 ↔ π ∣ a) (ram : π^(q-1) ∣ (q:R)) (nz : π≠0)
    (unit : red y≠0) (uy : IsUnit y) {a : R} (digit : x-y=π^(q-1)*a) (live : red a≠0) :
    ¬ ∃ u : L, u^q=ι x / ι y := by
  rintro ⟨u,h⟩
  obtain ⟨w,rfl⟩ := uy
  have ynz : ι (w:R) ≠ 0 := (w.isUnit.map ι).ne_zero
  have hi : IsIntegral R (u^q) := by
    rw [h,div_eq_mul_inv,←map_units_inv ι w,←map_mul]
    exact isIntegral_algebraMap
  obtain ⟨v,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hp.out.pos hi
  apply detect ker ram nz unit digit live
  exact ⟨v, IsFractionRing.injective R L (by rw [map_mul,map_pow,h,div_mul_cancel₀ _ ynz])⟩

#print axioms necessary
#print axioms detect
#print axioms field

end
end Proofs.Beal.VariableOrbitProjectDigit
