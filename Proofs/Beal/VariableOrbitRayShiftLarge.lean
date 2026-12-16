module

public import Proofs.Beal.VariableOrbitRayShiftDual
public import Proofs.Beal.VariableOrbitRayShiftDegree
import Mathlib.Tactic

/-! # Odd residue degrees and a fixed right exponent

For odd d = ordₚ(q) the signed orbit has size 2d. The polynomial
bound therefore removes every shift test once q ≤ d. If p ≥ q and
d < q, then d ≤ q−2 and p divides the d-term geometric sum in q.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftLarge
open VariableCusp VariableSplitWitt
open VariableOrbitRayShiftDual (square_order)
noncomputable section
set_option maxHeartbeats 950000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharP K q] [Finite K] {w : K}
    (h : VariableAwayFields.Range p q) (br : Branch) (odd : Odd q)
    (hw : IsPrimitiveRoot w p)

local notation "d" => orderOf (q:ZMod p)

theorem visible (degree : Odd d) (size : q ≤ d) : Shift h br odd hw :=
  VariableOrbitRayShiftDegree.all h odd hw br
    (by rw [VariableOrbitRayShiftCount.d,square_order degree]; exact size)

theorem divides : p ∣ q^d - 1 := by
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ hq.out.pos),
    Nat.cast_pow,Nat.cast_one,pow_orderOf_eq_one,sub_self]

include odd in
theorem enough (degree : Odd d) (size : q^(q-2) ≤ p) : q ≤ d := by
  by_contra! lt
  have pos : 0 < d := by obtain ⟨i,e⟩ := degree; omega
  have exp : d ≤ q-2 := by obtain ⟨i,e⟩ := degree; obtain ⟨j,f⟩ := odd; omega
  have := hp.out.pos
  have low := Nat.le_of_dvd (Nat.sub_pos_of_lt (one_lt_pow₀ hq.out.one_lt pos.ne'))
    (divides (p:=p) (q:=q))
  have high := (Nat.pow_le_pow_right hq.out.pos exp).trans size
  omega

theorem fixed (degree : Odd d) (size : q^(q-2) ≤ p) : Shift h br odd hw :=
  visible h br odd hw degree (enough odd degree size)

theorem geometric (degree : Odd d) (below : q ≤ p) (size : q^(q-2) ≤ (q-1)*p) :
    Shift h br odd hw := by
  apply visible h br odd hw degree
  by_contra! lt
  have pos : 0 < d := by obtain ⟨i,e⟩ := degree; omega
  have exp : d ≤ q-2 := by obtain ⟨i,e⟩ := degree; obtain ⟨j,f⟩ := odd; omega
  have high := (Nat.pow_le_pow_right hq.out.pos exp).trans size
  have lo : 1 < q^d := one_lt_pow₀ hq.out.one_lt pos.ne'
  have qp := hq.out.one_lt
  have cd := (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (show 0 < q-1 by omega) (by omega))).symm
  have div : (q-1)*p ∣ q^d-1 := cd.mul_dvd_of_dvd_of_dvd (by simpa using Nat.sub_dvd_pow_sub_pow q 1 d) (divides (p:=p) (q:=q))
  have := Nat.le_of_dvd (by omega : 0 < q^d-1) div
  omega

#print axioms visible
#print axioms fixed
#print axioms geometric

end
end Proofs.Beal.VariableOrbitRayShiftLarge
