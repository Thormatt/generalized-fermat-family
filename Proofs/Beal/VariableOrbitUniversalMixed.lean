module

public import Proofs.Beal.VariableOrbitUniversalAlgebra
public import Proofs.Beal.VariableOrbitProgressionMixed
import Mathlib.Tactic

/-! # All mixed certificates as divisibilities of the odd projector -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalMixed
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open MonoidAlgebra
open VariableOrbitProgressionConvolution (M coeff_pack)
open VariableOrbitUniversalAlgebra (B)
open VariableOrbitProgressionMixed (weights)
open VariableOrbitProgressionBase (read write read_write output target)
open VariableOrbitCompositeCertificate (Certificate)
open VariableOrbitCompositeProjection (row)
open VariableOrbitCompositeKill (Table)
variable {p q t : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
  (h : p≠q) (odd : Odd q)
  (lo : 1<t) (hi : t<q-1) (ev : Even t)
local notation "U" => (ZMod p)ˣ

local notation "Q" => ZMod q
include odd

section
include lo hi ev

theorem formula (i : U) : (row h t i:Q) = (B p q t).coeff i := by
  have pos : 0 < q-1-t := by omega
  have lt : q-1-t < q-1 := by omega
  have even : Even (q-1-t) := by
    obtain ⟨k,hk⟩ := odd
    obtain ⟨u,hu⟩ := ev
    exact ⟨k-u,by omega⟩
  rw [B,coeff_pack]
  exact VariableOrbitUniversalRows.formula h pos lt even rfl i

theorem table (L : ℕ → ℕ) : Certificate h t L ↔ B p q t * read p q L = M p q := by
  have e (j : U) :
      (B p q t * read p q L).coeff j⁻¹ = (M p q).coeff j⁻¹ ↔
      ((∑ i : U, row h t i * L ((j*i:U):ZMod p).val) + (if j= -1 then 1 else 0))
        ≡ (if j=1 then 1 else 0) [MOD q] := by
    simp only [output,target,←ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_sum,
      Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,formula h odd lo hi ev]
    exact eq_sub_iff_add_eq
  constructor
  · intro ok
    apply MonoidAlgebra.ext
    ext j
    simpa only [inv_inv] using (e j⁻¹).mpr (ok j⁻¹)
  · intro ok j
    exact (e j).mp (by rw [ok])

theorem criterion : (∃ L, Certificate h t L) ↔ B p q t ∣ M p q := by
  constructor
  · rintro ⟨L,ok⟩
    exact ⟨read p q L,((table h odd lo hi ev L).mp ok).symm⟩
  · rintro ⟨f,e⟩
    exact ⟨write f,(table h odd lo hi ev _).mpr (by rw [read_write,←e])⟩

end

theorem all_rows : Table h ↔ ∀ i ∈ weights q, B p q i ∣ M p q := by
  constructor
  · intro l i hi
    obtain ⟨m,e⟩ := Finset.mem_filter.mp hi
    obtain ⟨low,high⟩ := Finset.mem_Ico.mp m
    exact (criterion h odd low high e).mp (l i low high e)
  intro l i low high e
  exact (criterion h odd low high e).mpr (l i (Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨low,high⟩,e⟩))

#print axioms table
#print axioms criterion
#print axioms all_rows

end
end Proofs.Beal.VariableOrbitUniversalMixed
