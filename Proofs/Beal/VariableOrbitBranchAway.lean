module

public import Proofs.Beal.VariableOrbitBranchAction
import Mathlib.Tactic

/-! # Unit order of the common target for every odd conductor prime

The powers of 1-z in the target cancel. Each remaining factor 1+w,
for w of odd prime order, has an inverse given by a geometric sum.
This also controls the primes over the conductor.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBranchAway
noncomputable section
open NumberField IsDedekindDomain VariableOrbitBranchUnit VariableOrbitSevenVirtual
open VariableCusp
set_option maxHeartbeats 700000

variable {p : ℕ} [hp : Fact p.Prime] {E L : Type*} [Field E] [Field L]
  {z : E} (ho : Odd p) (hz : IsPrimitiveRoot z p)
  {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

include ho hz in
theorem plus (V : Valuation E Γ) : V (1+z) = 1 := by
  have all : V z=1 := (pow_eq_one_iff_of_nonneg zero_le hp.out.ne_zero).mp
    (by rw [←map_pow,hz.pow_eq_one,map_one])
  apply le_antisymm (V.map_add_le (map_one V).le all.le)
  obtain ⟨k,e⟩ := ho
  let s := ∑ i ∈ Finset.range k, (z^2)^i
  have inv : 1 = (1+z) * (-(z*s)) := by
    have hs : s * (z^2-1) = (z^2)^k-1 := geom_sum_mul _ _
    have h := hz.pow_eq_one
    rw [e,pow_succ,pow_mul] at h
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hz.ne_one hp.out.one_lt))
    linear_combination z * hs + h
  have le : V s ≤ 1 := V.map_sum_le (fun i _ => by simp [all])
  have h := congrArg V inv
  rw [map_one,map_mul] at h
  exact h.trans_le (mul_le_of_le_one_right zero_le (by simpa [all] using le :
    V (-(z*s)) ≤ 1))

theorem unit (i : E →+* L) (V : Valuation L Γ) : V (i (D ho hz:E)) = 1 := by
  have h := hz.map_of_injective i.injective
  simp only [D_eq,map_pow,map_div₀,map_add,map_one,plus ho h V,
    plus ho (h.pow_of_coprime 2 ho.coprime_two_left) V,one_pow,div_one]

variable [NumberField L]

theorem order (i : E →+* L) (v : HeightOneSpectrum (𝓞 L)) :
    WithZero.log (v.valuation L (i (D ho hz:E))) = 0 := by
  rw [unit ho hz i,WithZero.log_one]

theorem away (q : ℕ) (i : E →+* L) :
    Away p q (Units.map i.toMonoidHom (D ho hz)) := by
  intro v _
  change (q:ℤ) ∣ WithZero.log (v.valuation L (i (D ho hz:E)))
  rw [order ho hz i v]
  exact dvd_zero _

/-- The original branch values have q-divisible order away from p,
including at dyadic places. -/
theorem eta_away [CharZero E] (q : ℕ) [NeZero q] (i : E →+* L) (br : Branch) :
    Away p q (Units.map i.toMonoidHom (η q ho hz br)) := by
  intro v bad
  obtain ⟨γ,e⟩ := VariableExceptional.good_beta ho (hz.map_of_injective i.injective)
    (scale p q (i z) br) (show beta p q (i z) br = _ from rfl) v
    (by simpa only [map_natCast] using (v.valuation_eq_one_iff_notMem (K:=L)).mpr bad)
  change (q:ℤ) ∣ WithZero.log (v.valuation L (i (((2*beta p q z br)⁻¹)^2)))
  rw [map_pow,map_inv₀,map_mul,map_ofNat,map_beta,map_pow,map_inv₀,e,
    WithZero.log_pow,WithZero.log_inv,WithZero.log_pow,nsmul_eq_mul,nsmul_eq_mul]
  exact dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_mul_right _ _)) _

#print axioms unit
#print axioms order
#print axioms away
#print axioms eta_away
end
end Proofs.Beal.VariableOrbitBranchAway
