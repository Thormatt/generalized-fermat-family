module

public import Proofs.Beal.VariableOrbitRankInfinityDistinct
public import Proofs.Beal.VariableOrbitRankInfinityFour
import Mathlib.Tactic

/-! # Four points in either admissible ordering at infinity -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityChoice
noncomputable section
set_option maxHeartbeats 1500000

open NumberField VariableOrbitRankInfinityDistinct
open VariableOrbitRankProduct (δ)
open VariableOrbitRankInfinityPower (Data)
open VariableOrbitRankInfinityFour (Four)
variable {K : Type*} [Field K] {p q g : ℕ} [Fact p.Prime] {z : K}

theorem choose (z : K) (three : (3:K) ≠ 0) : ∃ o : Bool, 2*C o z-1 ≠ 0 := by
  rcases VariableOrbitRankCross.choose (δ z) (δ (z^3)) (δ (z^4)) (δ (z^12)) three with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

variable [NumberField K] [IsCyclotomicExtension {p} ℚ K] {a b : ℤ}

theorem four (hz : IsPrimitiveRoot z p) (data : Data p q a b z) (hg : 2*g+1=q)
    (big : 32<p) {o : Bool} (t : 2*C o z-1 ≠ 0) :
    Four g q ((a:K)-b) ((a:K)+b) (C o z) z (J o z) (z^4) (L o z) := by
  have h := labels hz big o
  exact VariableOrbitRankInfinityFour.all hz data hg (by omega) rfl t h.xx h.jj h.kk h.ll
    h.ja h.ka h.la h.jk h.jl h.lk

#print axioms choose
#print axioms four

end
end Proofs.Beal.VariableOrbitRankInfinityChoice
