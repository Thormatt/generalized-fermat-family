module

public import Proofs.Beal.VariableOrbitUniversalReal
public import Proofs.Beal.VariableOrbitUniversalBase
public import Proofs.Beal.VariableOrbitUniversalMixed
public import Proofs.Beal.VariableOrbitProgressionProduct
import Mathlib.Tactic

/-! # One unit test for all three universal rows -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalProduct
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProgressionConvolution (R M z_sq two_unit)
open VariableOrbitProgressionProduct (join project product minus_square)
open VariableOrbitUniversalAlgebra
open VariableOrbitProgressionMixed (weights)
open VariableOrbitUniversalReal (product_zero)
open VariableOrbitProgressionFamily (Linear)
set_option maxHeartbeats 3000000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (ne : p≠q) (large : 2<p) (cls : (p:ZMod q)≠1) (odd : Odd q)

section
variable (p q)
def mixed : R p q := ∏ i ∈ weights q, B p q i
def H : R p q := A p q * mixed p q + C p q * (1-T p q) + T p q
end

include ne large cls odd in
theorem linear : Linear p q ↔ A p q ∣ M p q ∧ C p q ∣ P p q ∧
    ∀ i ∈ weights q, B p q i ∣ M p q := by
  rw [←VariableOrbitUniversalBase.criterion odd,
    ←VariableOrbitUniversalReal.criterion ne large cls odd,
    ←VariableOrbitUniversalMixed.all_rows ne odd]
  exact ⟨fun t => ⟨t.weights,t.digits,t.table ne⟩,
    fun t => ⟨t.1,t.2.1,fun _ => t.2.2⟩⟩

include odd in
theorem no_constant : T p q * A p q = 0 := by
  apply (two_unit p odd).mul_left_cancel
  linear_combination T p q*z_A (p:=p) (q:=q) - A p q*z_T (p:=p) (q:=q)

include cls in
theorem square : P p q * P p q=2*P p q := by
  unfold P
  linear_combination z_sq p q - 4*z_T (p:=p) (q:=q) + 4*T_sq cls

include cls odd in
theorem constant : H p q * T p q=T p q := by
  unfold H
  linear_combination mixed p q*no_constant (p:=p) odd + (1-C p q)*T_sq cls

include ne odd in
theorem minus : H p q * M p q=A p q*mixed p q*M p q := by
  unfold H M
  linear_combination (T p q - 1)*z_C ne odd - z_T (p:=p) (q:=q)

include cls odd in
theorem plus : H p q * P p q=C p q*P p q := by
  have a : A p q*P p q=0 := by
    unfold P
    linear_combination z_A (p:=p) (q:=q) - 2*no_constant (p:=p) odd
  unfold H
  linear_combination mixed p q*a + (1-C p q)*product_zero cls

include ne large cls odd in
theorem criterion : Linear p q ↔ IsUnit (H p q) := by
  rw [linear ne large cls odd]
  have u := two_unit p odd
  constructor
  · rintro ⟨a,c,b⟩
    have d : mixed p q ∣ M p q := product u minus_square _ _ b
    have m := project u minus_square (minus ne odd) (join u minus_square a d)
    have v := project u (square cls) (plus cls odd) c
    have w : H p q ∣ T p q := ⟨T p q,(constant cls odd).symm⟩
    apply isUnit_iff_dvd_one.mpr
    apply (u.dvd_mul_left).mp
    rw [show (2:R p q)*1=M p q + P p q + 2*T p q by unfold M P;ring]
    exact dvd_add (dvd_add m v) (dvd_mul_of_dvd_right w _)
  intro hu
  have m : A p q*mixed p q ∣ M p q := by
    apply (hu.dvd_mul_left).mp
    rw [minus ne odd]
    exact dvd_mul_right _ _
  refine ⟨(dvd_mul_right _ _).trans m,?_,?_⟩
  · apply (hu.dvd_mul_left).mp
    rw [plus cls odd]
    exact dvd_mul_right _ _
  intro i hi
  have d : B p q i ∣ mixed p q := Finset.dvd_prod_of_mem _ hi
  exact d.trans ((dvd_mul_left _ _).trans m)

#print axioms linear
#print axioms criterion

end
end Proofs.Beal.VariableOrbitUniversalProduct
