module

public import Proofs.Beal.VariableOrbitCMField
import Mathlib.Tactic

/-! # Right-prime units in the relative class formula -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMTorsion
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField
open VariableAwayFields (Range)
open VariableOrbitRankSubfield (F θ₀)
open VariableOrbitRankCriterion (D realField)
open scoped VariableOrbitCMField
open NumberField.Units

theorem primitive {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {x : torsion K} (hx : orderOf x = n) : IsPrimitiveRoot (x.val : K) n := by
  rw [IsPrimitiveRoot.coe_coe_iff, ← hx, ← Subgroup.orderOf_coe]
  exact IsPrimitiveRoot.orderOf _

theorem real_two (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    torsionOrder K = 2 := by
  have pos := torsionOrder_pos K
  have ev := even_iff_two_dvd.mp (even_torsionOrder K)
  by_contra ne
  have high : 2 < torsionOrder K := by omega
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := torsion K)
  have hz := NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt high (primitive hx)
  rw [← IsTotallyReal.finrank] at hz
  exact Module.finrank_pos.ne' hz

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)
variable [ho : Fact (Odd q)]
include ho

theorem coprime : q.Coprime (torsionOrder (F E h)) := by
  apply hq.out.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := torsion (F E h)) q hd
  let ι := algebraMap (F E h) E
  let y := ι (x.val : F E h)
  have hy : IsPrimitiveRoot y q := (primitive hx).map_of_injective ι.injective
  have invi : y = y⁻¹ := by
    have self : VariableOrbitRankInvolutions.τ E h y = y :=
      VariableOrbitRankSubfield.fixed E h (x.val : F E h)
    change VariableAwayFields.j E h (VariableOrbitRankInvolutions.conjugation E h y) = y at self
    rw [VariableOrbitRankInvolutions.conjugate E h hy.pow_eq_one, map_inv₀,
      VariableAwayFields.j_xi E h hy.pow_eq_one] at self
    exact self.symm
  have dv : q ∣ 2 := by
    apply (hy.pow_eq_one_iff_dvd 2).mp
    rw [sq]
    exact (congrArg (· * y) invi).trans (inv_mul_cancel₀ (hy.ne_zero hq.out.ne_zero))
  exact hq.out.ne_one (Nat.eq_one_of_dvd_coprimes ho.out.coprime_two_right (dvd_refl q) dv)

theorem index : q.Coprime (IsCMField.indexRealUnits (F E h)) := by
  rcases IsCMField.indexRealUnits_eq_one_or_two (F E h) with h1 | h2
  · rw [h1]; exact Nat.coprime_one_right q
  · rw [h2]; exact ho.out.coprime_two_right

#print axioms real_two
#print axioms coprime
#print axioms index

end
end Proofs.Beal.VariableOrbitCMTorsion
