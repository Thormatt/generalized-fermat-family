module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! # Prime divisors of the order of a nontrivial linear action -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomRealGroup
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

variable {q d : ℕ} [Fact q.Prime]
variable {V : Type*} [AddCommGroup V] [Module (ZMod q) V] [Module.Finite (ZMod q) V]
local notation "F" => ZMod q
local notation "n" => Module.finrank F V

theorem card (q : ℕ) [Fact q.Prime] (V : Type*) [AddCommGroup V]
    [Module (ZMod q) V] [Module.Finite (ZMod q) V] :
    Nat.card (LinearMap.GeneralLinearGroup (ZMod q) V) =
      ∏ i : Fin (Module.finrank (ZMod q) V), (q^(Module.finrank (ZMod q) V) - q^i.val) := by
  rw [← Nat.card_congr (Matrix.GeneralLinearGroup.toLin' (Module.finBasis (ZMod q) V)).toEquiv,
    Matrix.card_GL_field, ZMod.card]

/-- A nonidentity endomorphism of period dividing d gives a prime divisor
common to d and the order of the linear group. -/
theorem prime {f : Module.End F V} (hd : 0 < d) (per : f^d = 1) (ne : f ≠ 1) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ d ∧ ℓ ∣ ∏ i : Fin n, (q^n - q^i.val) := by
  have hf : IsUnit f := (isUnit_pow_iff hd.ne').mp (per.symm ▸ isUnit_one)
  let u : LinearMap.GeneralLinearGroup F V := hf.unit
  have du : u^d = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact per)
  have nu : orderOf u ≠ 1 := fun e => ne (congrArg Units.val (orderOf_eq_one_iff.mp e))
  obtain ⟨ℓ,hℓ,dv⟩ := Nat.exists_prime_and_dvd nu
  exact ⟨ℓ,hℓ,dv.trans (orderOf_dvd_of_pow_eq_one du),
    dv.trans ((orderOf_dvd_natCard u).trans (dvd_of_eq (card q V)))⟩

#print axioms card
#print axioms prime

end
end Proofs.Beal.VariableOrbitRoomRealGroup
