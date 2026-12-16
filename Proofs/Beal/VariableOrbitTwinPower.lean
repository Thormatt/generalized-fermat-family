module

public import Proofs.Beal.VariableOrbitTwinCross
public import Proofs.Beal.VariableOrbitRankInfinityLabels
import Mathlib.Tactic

/-! # Common q-power ratios for both single-factor triples

Take two ratios with the same denominator. All normalization factors
disappear before either q-th root is chosen.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinPower
noncomputable section
set_option maxHeartbeats 1500000

open NumberField
open VariableOrbitRankProduct (Y)
open VariableOrbitRankInfinityPower (Data)
open VariableOrbitRankInfinityLabels (ratio Y_ne)
open VariableOrbitTwinPoles (j k l labels)

variable {p q : ℕ} [hp : Fact p.Prime] {a b : ℤ}
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    {z : B} (hz : IsPrimitiveRoot z p) (big : 7 ≤ p) (data : Data p q a b z)

local notation "D" => ((a:B)-b)
local notation "S" => ((a:B)+b)
include hz big data

theorem paired (o : Bool) :
    Y D S (j o z) ≠ 0 ∧ Y D S (k o z) ≠ 0 ∧ Y D S (l o z) ≠ 0 ∧
    ∃ v : B, v^q = Y D S (j o z) * Y D S (k o z) / Y D S (l o z)^2 := by
  obtain ⟨hj,hk,hl⟩ := labels hz big o
  have ne (x : B) (hx : IsPrimitiveRoot x p) :=
    Y_ne hz data hx.pow_eq_one (hx.ne_one hp.out.one_lt)
  have root (x : B) (hx : IsPrimitiveRoot x p) :=
    ratio hz data hx.pow_eq_one hl.pow_eq_one (hx.ne_one hp.out.one_lt) (hl.ne_one hp.out.one_lt)
  obtain ⟨u,hu⟩ := root _ hj
  obtain ⟨v,hv⟩ := root _ hk
  refine ⟨ne _ hj,ne _ hk,ne _ hl,u*v,?_⟩
  rw [mul_pow,hu,hv,div_mul_div_comm,sq]

#print axioms paired

end
end Proofs.Beal.VariableOrbitTwinPower
