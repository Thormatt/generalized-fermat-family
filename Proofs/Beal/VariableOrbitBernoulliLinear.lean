module

public import Proofs.Beal.VariableOrbitBernoulliBase
public import Proofs.Beal.VariableOrbitBernoulliReal
public import Proofs.Beal.VariableOrbitBernoulliMixed
public import Proofs.Beal.VariableOrbitUniversalOrder
import Mathlib.Tactic

/-! # All linear conditions in divided Bernoulli coordinates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliLinear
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
open VariableOrbitBernoulliFinite (row)
open VariableOrbitProgressionFamily (Linear)
variable (ne : p≠q) (large : 2<p) (odd : Odd q)

def Degrees (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  (p:ZMod q)≠1 ∧ row p q (q-1) ∣ P p q ∧
    ∀ n : ℕ, 0<n → n<q → Odd n → row p q n ∣ M p q

theorem split (f : ℕ → Prop) :
    (∀ n : ℕ, 0<n → n<q → Odd n → f n) ↔
      f 1 ∧ ∀ n : ℕ, 1<n → n<q → Odd n → f n := by
  constructor
  · exact fun h => ⟨h 1 (by decide) hq.out.one_lt odd_one,
      fun n lo hi o => h n (by omega) hi o⟩
  rintro ⟨a,b⟩ n lo hi o
  by_cases e : n=1
  · rwa [e]
  exact b n (by omega) hi o

include ne large odd

theorem criterion : Linear p q ↔ Degrees p q := by
  by_cases cls : (p:F)=1
  · exact iff_of_false (fun l => VariableOrbitUniversalOrder.necessary large odd l cls)
      (fun d => d.1 cls)
  rw [VariableOrbitUniversalProduct.linear ne large cls odd,
      VariableOrbitBernoulliBase.criterion ne odd,VariableOrbitBernoulliReal.real ne,
      VariableOrbitBernoulliMixed.all_rows odd,Degrees,and_iff_right cls,
      split (q:=q) (fun n => row p q n ∣ M p q)]
  tauto

#print axioms split
#print axioms criterion

end
end Proofs.Beal.VariableOrbitBernoulliLinear
