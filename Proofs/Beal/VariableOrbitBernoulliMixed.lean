module

public import Proofs.Beal.VariableOrbitBernoulliFinite
import Mathlib.Tactic

/-! # The mixed rows are exactly the remaining odd Bernoulli degrees -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliMixed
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
open VariableOrbitProgressionMixed (weights)

theorem convert (t : ℕ) : B p q t = -(2*row p q (q-t)) := by
  apply MonoidAlgebra.ext
  ext i
  rw [B,coeff_pack,coeff_neg,Finsupp.neg_apply,two_mul (row p q (q-t)),coeff_add,Finsupp.add_apply,coordinate,
    show q-t-1=q-1-t by omega]
  ring

theorem criterion (odd : Odd q) (t : ℕ) :
    B p q t ∣ M p q ↔ row p q (q-t) ∣ M p q := by
  rw [convert,neg_dvd]
  constructor
  · exact fun h => (dvd_mul_left _ _).trans h
  intro h
  have res := mul_dvd_mul (show (2:R p q)∣1 from (two_unit p odd).dvd) h
  rwa [one_mul] at res

omit hp hq in
theorem reindex (odd : Odd q) (f : ℕ → Prop) :
    (∀ t ∈ weights q, f (q-t)) ↔ (∀ n, 1<n → n<q → Odd n → f n) := by
  obtain ⟨k,hk⟩ := odd
  simp only [weights,mem_filter,mem_Ico]
  constructor
  · rintro h n lo hi ⟨a,ha⟩
    have z := h (q-n) ⟨⟨by omega,by omega⟩,⟨k-a,by omega⟩⟩
    rwa [Nat.sub_sub_self hi.le] at z
  · rintro h t ⟨⟨lo,hi⟩,a,ha⟩
    exact h _ (by omega) (by omega) ⟨k-a,by omega⟩

theorem all_rows (odd : Odd q) :
    (∀ t ∈ weights q, B p q t ∣ M p q) ↔
    ∀ n, 1<n → n<q → Odd n → row p q n ∣ M p q := by
  simp only [criterion odd]
  exact reindex odd (fun n => row p q n ∣ M p q)

#print axioms convert
#print axioms criterion
#print axioms reindex
#print axioms all_rows

end
end Proofs.Beal.VariableOrbitBernoulliMixed
