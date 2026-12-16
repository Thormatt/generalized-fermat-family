module

public import Proofs.Beal.VariableOrbitBernoulliFinite
import Mathlib.Tactic

/-! # The harmonic dual is the divided Bernoulli row in degree q minus one -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliReal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset MonoidAlgebra
open VariableOrbitProgressionConvolution (R M z pack coeff_pack two_unit two_ne)
open VariableOrbitUniversalCut (label prime_ne)
open VariableOrbitUniversalRows (partialSum)
open VariableOrbitUniversalAlgebra (A B C P)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q
open VariableOrbitBernoulliFinite (row coordinate)
open VariableOrbitProgressionHarmonic (harmonic)

theorem last {x : F} (nz : x≠0) : x^(q-2)=x⁻¹ := by
  apply mul_right_cancel₀ nz
  rw [←pow_succ,show q-2+1=q-1 by have := hq.out.two_le;omega,
    ZMod.pow_card_sub_one_eq_one nz,inv_mul_cancel₀ nz]

theorem inverse (a : F) : partialSum q (q-2) a.val=harmonic q a.val := by
  rw [partialSum,VariableOrbitProgressionHarmonic.harmonic]
  refine sum_congr rfl fun i hi => last ?_
  obtain ⟨lo,lt⟩ := mem_Ico.mp hi
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt lo (by have := a.val_lt;omega)

theorem real (ne : p≠q) : C p q=row p q (q-1) := by
  apply MonoidAlgebra.ext
  ext i
  rw [C,coeff_pack,VariableOrbitUniversalDigits.C,coordinate,
    show q-1-1=q-2 by omega,last (neg_ne_zero.mpr (prime_ne ne)),inv_neg,
    neg_mul,neg_neg,inverse]

#print axioms last
#print axioms inverse
#print axioms real

end
end Proofs.Beal.VariableOrbitBernoulliReal
