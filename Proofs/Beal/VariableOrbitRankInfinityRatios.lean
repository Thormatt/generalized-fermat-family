module

public import Proofs.Beal.VariableOrbitRankInfinityLabels
import Mathlib.Tactic

/-! # The paired q-th power at infinity

Every label denotes a p-th root. The inequality of two real coordinates
rules out both a trivial sum and a trivial difference label on that edge.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityRatios
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

open NumberField VariableOrbitRankProduct
open VariableOrbitRankInfinityPower (Data)
open VariableOrbitRankInfinityLabels (Y_ne)

variable {p q : ℕ} [hp : Fact p.Prime] {a b : ℤ}
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    {z : B} (hz : IsPrimitiveRoot z p) (data : Data p q a b z)
local notation "D" => ((a:B)-b)
local notation "S" => ((a:B)+b)

omit [NumberField B] [IsCyclotomicExtension {p} ℚ B] in
theorem edge {x y : B} (xx : x^p=1) (yy : y^p=1) (ne : δ y ≠ δ x) :
    (x*y)^p=1 ∧ (x/y)^p=1 ∧ x*y≠1 ∧ x/y≠1 := by
  have nx : x≠0 := by
    intro e
    rw [e,zero_pow hp.out.ne_zero] at xx
    exact zero_ne_one xx
  have ny : y≠0 := by
    intro e
    rw [e,zero_pow hp.out.ne_zero] at yy
    exact zero_ne_one yy
  have h := mul_ne_zero nx (sub_ne_zero.mpr ne)
  rw [← factor x y nx ny] at h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  exact ⟨by rw [mul_pow,xx,yy,one_mul],by rw [div_pow,xx,yy,div_one],
    (sub_ne_zero.mp h₁).symm,(sub_ne_zero.mp h₂).symm⟩

include hz data

theorem Z_ne {x y : B} (xx : x^p=1) (yy : y^p=1) (ne : δ y ≠ δ x) :
    Z D S x y ≠ 0 := by
  obtain ⟨px,py,nx,ny⟩ := edge xx yy ne
  exact mul_ne_zero (Y_ne hz data px nx) (Y_ne hz data py ny)

theorem ratio {x j l : B} (xx : x^p=1) (jj : j^p=1) (ll : l^p=1)
    (ja : δ j ≠ δ x) (la : δ l ≠ δ x) :
    ∃ v : B, v^q = Z D S x j / Z D S x l := by
  obtain ⟨p₁,p₂,n₁,n₂⟩ := edge xx jj ja
  obtain ⟨p₃,p₄,n₃,n₄⟩ := edge xx ll la
  obtain ⟨u,hu⟩ := VariableOrbitRankInfinityLabels.ratio hz data p₁ p₃ n₁ n₃
  obtain ⟨v,hv⟩ := VariableOrbitRankInfinityLabels.ratio hz data p₂ p₄ n₂ n₄
  refine ⟨u*v,?_⟩
  rw [mul_pow,hu,hv,div_mul_div_comm]
  rfl

theorem paired {x j k l : B} (xx : x^p=1) (jj : j^p=1) (kk : k^p=1) (ll : l^p=1)
    (ja : δ j ≠ δ x) (ka : δ k ≠ δ x) (la : δ l ≠ δ x) :
    Z D S x j ≠ 0 ∧ Z D S x k ≠ 0 ∧ Z D S x l ≠ 0 ∧
      ∃ v : B, v^q = Z D S x j * Z D S x k / (Z D S x l)^2 := by
  obtain ⟨u,hu⟩ := ratio hz data xx jj ll ja la
  obtain ⟨v,hv⟩ := ratio hz data xx kk ll ka la
  refine ⟨Z_ne hz data xx jj ja,Z_ne hz data xx kk ka,Z_ne hz data xx ll la,u*v,?_⟩
  rw [mul_pow,hu,hv,div_mul_div_comm,sq]

#print axioms edge
#print axioms Z_ne
#print axioms ratio
#print axioms paired

end
end Proofs.Beal.VariableOrbitRankInfinityRatios
