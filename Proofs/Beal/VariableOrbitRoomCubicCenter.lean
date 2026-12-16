module

public import Proofs.Beal.VariableRoot
public import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic

/-! # Canonical residue of the common cubic parameter -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicCenter
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {K M : Type*} [Field K] [Field M] [Finite K] [Finite M]

def center (q g : ℕ) [Fact q.Prime] [CharP K q] (δ : K) : K :=
  (frobeniusEquiv K q).symm (2/δ^(g+1))

theorem center_pow (q g : ℕ) [Fact q.Prime] [CharP K q] (δ : K) :
    center q g δ ^ q = 2/δ^(g+1) :=
  (frobeniusEquiv K q).apply_symm_apply _

theorem center_ne {q g : ℕ} [Fact q.Prime] [CharP K q] {δ : K}
    (hg : 2*g+1=q) (nd : δ≠0) : center q g δ≠0 := by
  intro z
  have e := center_pow q g δ
  rw [z,zero_pow (by omega)] at e
  exact div_ne_zero (VariableCusp.residue_two_ne hg) (pow_ne_zero _ nd) e.symm

theorem map_center (q g : ℕ) [Fact q.Prime] [CharP K q] [CharP M q] (φ : K →+* M) (δ : K) :
    φ (center q g δ) = center q g (φ δ) := by
  apply (frobenius M q).injective
  rw [frobenius_def,frobenius_def,←map_pow,center_pow,center_pow,map_div₀,map_pow,map_ofNat]

#print axioms center_pow
#print axioms center_ne
#print axioms map_center

end
end Proofs.Beal.VariableOrbitRoomCubicCenter
