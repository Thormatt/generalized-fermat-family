module

public import Proofs.Beal.VariableOrbitProgressionMixed
public import Proofs.Beal.VariableOrbitProgressionReal
public import Proofs.Beal.VariableOrbitProgressionFamily
import Mathlib.Tactic

/-! # One unit test for all the remaining linear conditions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionProduct
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProgressionConvolution
open VariableOrbitProgressionMixed (weights)
open VariableOrbitProgressionReal (product_zero)
open VariableOrbitProgressionFamily (Linear)
set_option maxHeartbeats 3000000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (large : q<p) (cls : (p:ZMod q)= -1) (odd : Odd q)

section
variable (p q)
def mixed : R p q := ∏ i ∈ weights q, B p q i
def H : R p q := A p q * mixed p q + C p q * (1-T p q) + T p q
end

include large cls odd in
theorem linear : Linear p q ↔ A p q ∣ M p q ∧ C p q ∣ P p q ∧
    ∀ i ∈ weights q, B p q i ∣ M p q := by
  rw [←VariableOrbitProgressionBase.criterion cls odd,
    ←VariableOrbitProgressionReal.criterion large cls odd,
    ←VariableOrbitProgressionMixed.all_rows large.ne' cls odd]
  exact ⟨fun t => ⟨t.weights,t.digits,t.table large.ne'⟩,
    fun t => ⟨t.1,t.2.1,fun _ => t.2.2⟩⟩

section Projection
variable {S : Type*} [CommRing S] {a b e f : S}
    (inv : IsUnit (2:S)) (sq : e*e=2*e)
include inv sq

theorem join (x : a∣e) (y : b∣e) : a*b∣e := by
  apply (inv.dvd_mul_left).mp
  rw [←sq]
  exact mul_dvd_mul x y

theorem product (I : Finset ℕ) (r : ℕ → S) (h : ∀ i ∈ I, r i∣e) : (∏ i ∈ I, r i)∣e := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i s ni ih =>
    rw [Finset.prod_insert ni]
    exact join inv sq (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem project (eq : f*e=a*e) (x : a∣e) : f∣e := by
  have d : f∣a*e := ⟨e,eq.symm⟩
  exact d.trans (join inv sq x dvd_rfl)
end Projection

omit hp in
theorem minus_square : M p q * M p q = 2*M p q := by
  rw [VariableOrbitProgressionBase.twice,two_mul]

include cls odd

theorem no_constant : T p q * A p q = 0 := by
  apply (two_unit p odd).mul_left_cancel
  linear_combination T p q*z_A cls - A p q*z_T (p:=p) (q:=q)

theorem square : P p q * P p q=2*P p q := by
  unfold P
  linear_combination z_sq p q - 4*z_T (p:=p) (q:=q) + 4*T_sq cls odd

theorem constant : H p q * T p q=T p q := by
  unfold H
  linear_combination mixed p q*no_constant cls odd + (1-C p q)*T_sq cls odd

include large in
theorem minus : H p q * M p q=A p q*mixed p q*M p q := by
  unfold H M
  linear_combination (T p q - 1)*z_C large cls odd - z_T (p:=p) (q:=q)

theorem plus : H p q * P p q=C p q*P p q := by
  have a : A p q*P p q=0 := by
    unfold P
    linear_combination z_A cls - 2*no_constant cls odd
  unfold H
  linear_combination mixed p q*a + (1-C p q)*product_zero cls odd

include large in
theorem criterion : Linear p q ↔ IsUnit (H p q) := by
  rw [linear large cls odd]
  have u := two_unit p odd
  constructor
  · rintro ⟨a,c,b⟩
    have d : mixed p q ∣ M p q := product u minus_square _ _ b
    have m := project u minus_square (minus large cls odd) (join u minus_square a d)
    have v := project u (square cls odd) (plus cls odd) c
    have w : H p q ∣ T p q := ⟨T p q,(constant cls odd).symm⟩
    apply isUnit_iff_dvd_one.mpr
    apply (u.dvd_mul_left).mp
    rw [show (2:R p q)*1=M p q + P p q + 2*T p q by unfold M P;ring]
    exact dvd_add (dvd_add m v) (dvd_mul_of_dvd_right w _)
  intro hu
  have m : A p q*mixed p q ∣ M p q := by
    apply (hu.dvd_mul_left).mp
    rw [minus large cls odd]
    exact dvd_mul_right _ _
  refine ⟨(dvd_mul_right _ _).trans m,?_,?_⟩
  · apply (hu.dvd_mul_left).mp
    rw [plus cls odd]
    exact dvd_mul_right _ _
  intro i hi
  have d : B p q i ∣ mixed p q := Finset.dvd_prod_of_mem _ hi
  exact d.trans ((dvd_mul_left _ _).trans m)

#print axioms linear
#print axioms project
#print axioms criterion

end
end Proofs.Beal.VariableOrbitProgressionProduct
