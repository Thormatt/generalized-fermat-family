module

public import Proofs.Beal.VariableOrbitSafeFourier
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-! # Reading a failed divisibility at a field character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeField
open Finset MonoidAlgebra VariableOrbitProgressionConvolution
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 6500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type} [Field K] (φ : R p q →+* K)
local notation "U" => (ZMod p)ˣ

def π : ZMod q →+* K := φ.comp singleOneRingHom

def χ : U →* K := φ.toMonoidHom.comp (MonoidAlgebra.of (ZMod q) U)

theorem at_sign : χ φ (-1) = φ (z p q) := rfl

omit hp in
include φ in
theorem field : CharP K q where
  cast_eq_zero_iff n := by
    rw [←map_natCast (π φ),map_eq_zero_iff _ (π φ).injective,ZMod.natCast_eq_zero_iff]

theorem expansion (f : R p q) : φ f = ∑ i : U, π φ (f.coeff i) * χ φ i := by
  have e (i : U) : π φ (f.coeff i)*χ φ i = φ (single i (f.coeff i)) := by
    change φ (single (1:U) _)*φ (single i 1)=_
    rw [←map_mul,single_mul_single,one_mul,mul_one]
  simp_rw [e]
  rw [←map_sum]
  apply congrArg φ
  apply MonoidAlgebra.ext
  ext i
  simp [coeff_sum,coeff_single]

omit hp in
theorem test {f D : R p q} (sq : D*D=2*D)
    (ok : ∀ (K : Type) [Field K] (φ : R p q →+* K), φ f=0 → φ D=2 → False) :
    f ∣ D := by
  by_cases e : Ideal.span ({f,2-D} : Set (R p q)) = ⊤
  · have one : (1:R p q) ∈ Ideal.span ({f,2-D} : Set (R p q)) := by rw [e]; exact trivial
    obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp one
    exact ⟨a*D,by linear_combination -D*h - b*sq⟩
  obtain ⟨I,m,le⟩ := Ideal.exists_le_maximal _ e
  let _ : I.IsMaximal := m
  let _ : Field (R p q ⧸ I) := Ideal.Quotient.field I
  let φ := Ideal.Quotient.mk I
  have zero : φ f=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (le (Ideal.subset_span (by simp)))
  have two : φ (2-D)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (le (Ideal.subset_span (by simp)))
  rw [map_sub,map_ofNat,sub_eq_zero] at two
  exact (ok _ φ zero two.symm).elim

#print axioms field
#print axioms expansion
#print axioms test

end
end Proofs.Beal.VariableOrbitSafeField
