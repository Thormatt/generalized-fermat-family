module

public import Proofs.Beal.VariableOrbitReverseRange
public import Proofs.Beal.VariableOrbitJacobiInfinite
import Mathlib.Tactic

/-! # From the rational first resultant to the Jacobi certificate at every conductor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseBase
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitReverseRange (Initial limit initial size)
open VariableOrbitProgressionConvolution (M)
open VariableOrbitUniversalAlgebra (B)
open VariableOrbitRayTraceProfile (Infinity)
variable {p q k : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ

theorem base (lt : p<q) (odd : Odd q) (pos : 1≤k) (ok : Initial p q k) :
    ∃ W, Certificate q (-1:U) W := by
  rw [VariableOrbitUniversalBase.criterion odd,VariableOrbitBernoulliBase.criterion lt.ne odd]
  exact ok 1 pos odd_one

theorem mixed (odd : Odd q) (ok : Initial p q k)
    {t : ℕ} (hi : t<q) (ev : Even t) (small : q-t≤k) :
    B p q t ∣ M p q := by
  rw [VariableOrbitBernoulliMixed.criterion odd]
  exact ok _ small (by obtain ⟨i,e⟩ := odd;obtain ⟨j,f⟩ := ev; exact ⟨i-j,by omega⟩)

theorem fixed (large : 2<p) (pos : 1≤k) (high : limit p k<q) :
    p<q ∧ Odd q ∧ q.Coprime (p-1) ∧ (∃ W, Certificate q (-1:U) W) ∧
    (Odd (orderOf (q:ZMod p)) → Infinity p q (orderOf (q:ZMod p))) ∧
    ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K],
      VariableQuotient.NoInvertedClasses q K := by
  have lt := (Nat.le_add_right p k).trans_lt ((size p k).trans_lt high)
  have odd := hq.out.odd_of_ne_two (large.trans lt).ne'
  have cop := hq.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (show 0<p-1 by omega) (by omega))
  obtain ⟨W,test⟩ := base lt odd pos (initial large high)
  refine ⟨lt,odd,cop,⟨W,test⟩,fun d =>
    VariableOrbitJacobiInfinity.conjugation large odd d rfl test,?_⟩
  intro K _ _ _ _
  exact VariableOrbitClassInput.of_inverse (IsCyclotomicExtension.zeta_spec p ℚ K) large odd test

#print axioms base
#print axioms mixed
#print axioms fixed

end
end Proofs.Beal.VariableOrbitReverseBase
