module

public import Proofs.Beal.VariableOrbitMotionExclusion
public import Proofs.Beal.VariableOrbitBranchUnit
import Mathlib.Tactic

/-! # The branch character is the image of the global shift -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionBranch
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableLocalization VariableCover VariableSplitStable
open VariableExclusion (powerClass)
open VariableOrbitLastPreimage (active)
variable {q : ℕ} [Fact q.Prime] [odd : Fact (Odd q)]
    {E K : Type*} [Field E] [Field K] [CharZero K] {β : E}
    {d b : K} [IsDedekindDomain (Cover q d)]
    (f : E →+* K) (v : Eˣ) (hb : b^2=d) (ne : b≠0)

theorem character (value : (v:E)=((2*β)⁻¹)^2) (sign : f β=b) :
    VariableSplitSigned.signedCharacter q hb ne (generator q b hb) =
    powerMap q f (powerClass q v) := by
  obtain ⟨u,eq,hu⟩ := VariableSplitTorsion.signed_generator (q:=q) hb ne
  rw [hu]
  change powerClass q u=powerClass q (Units.map f.toMonoidHom v)
  apply VariableOrbitBranchUnit.class_eq.mpr
  refine ⟨-1,?_⟩
  change (u:K)=f (v:E)*(-1:K)^q
  rw [eq,odd.out.neg_one_pow,value,map_pow,map_inv₀,map_mul,map_ofNat,sign,inv_pow,mul_neg_one]

omit [CharZero K] [Fact q.Prime] [Fact (Odd q)] in
theorem fixed (Φ : K →+* K) (sq : ∀ y, Φ (f y)=f y) :
    powerMap q Φ (powerMap q f (powerClass q v))=powerMap q f (powerClass q v) :=
  congrArg (powerClass q) (Units.ext (sq (v:E)))

#print axioms character
#print axioms fixed

end
end Proofs.Beal.VariableOrbitMotionBranch
