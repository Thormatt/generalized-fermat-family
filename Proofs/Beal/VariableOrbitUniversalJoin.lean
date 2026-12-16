module

public import Proofs.Beal.VariableOrbitUniversalPolynomial
public import Proofs.Beal.VariableOrbitUniversalCyclotomic
import Mathlib.Tactic

/-! # A joint gcd for the multiplicative and cyclotomic factors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalJoin
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitUniversalPolynomial (F)
open VariableOrbitUniversalShift (S)
open VariableOrbitUniversalCyclotomic (Visible separate)
open VariableOrbitProgressionFamily (Linear)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ

theorem combine {R : Type*} [CommRing R] {u v : R} (cop : IsCoprime u v) (f s : R) :
    IsCoprime (f*v+s*u) (u*v) ↔ IsCoprime f u ∧ IsCoprime s v := by
  rw [IsCoprime.mul_right_iff,IsCoprime.add_mul_right_left_iff,
    IsCoprime.mul_add_right_left_iff,IsCoprime.mul_left_iff,IsCoprime.mul_left_iff]
  exact ⟨fun t => ⟨t.1.1,t.2.1⟩,fun t => ⟨⟨t.1,cop.symm⟩,⟨t.2,cop⟩⟩⟩

def modulus (p q : ℕ) : (ZMod q)[X] := (X^(p-1)-1)*cyclotomic p (ZMod q)

def J (q : ℕ) [Fact q.Prime] (g : U) : (ZMod q)[X] :=
  F q g*cyclotomic p (ZMod q)+S p q*(X^(p-1)-1)

variable (h : VariableAwayFields.Range p q) (odd : Odd q)

theorem criterion (g : U) :
    IsCoprime (J q g) (modulus p q) ↔ (orderOf g=p-1 ∧ Linear p q) ∧ Visible h odd := by
  rw [J,modulus,combine (separate h),
    VariableOrbitUniversalPolynomial.criterion h.ne.symm h.odd odd,
    VariableOrbitUniversalCyclotomic.criterion h odd]

#print axioms combine
#print axioms criterion

end
end Proofs.Beal.VariableOrbitUniversalJoin
