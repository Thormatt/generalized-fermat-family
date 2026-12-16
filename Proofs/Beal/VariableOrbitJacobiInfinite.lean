module

public import Proofs.Beal.VariableOrbitJacobiAxisClassify
public import Proofs.Beal.VariableOrbitClassInput
public import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-! # Infinitely many prime exponents pass the Jacobi and simultaneous trace tests -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiInfinite
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitRayTraceProfile (Axis Infinity)
open VariableOrbitJacobiLinear (Certificate)

variable {p : ℕ} [hp : Fact p.Prime]

/-- Only the listed tests are asserted. This does not include the slope,
real-unit or local shift tests, or the interior global conditions. -/
def Pass (p : ℕ) [Fact p.Prime] (q : ℕ) : Prop :=
  ∃ _ : Fact q.Prime, p < q ∧ Odd q ∧ q.Coprime (p-1) ∧
    (∃ W, Certificate q (-1 : (ZMod p)ˣ) W) ∧
    Axis p q (orderOf (q:ZMod p)) ∧ Infinity p q (orderOf (q:ZMod p)) ∧
    ∀ (B : Type) [Field B] [NumberField B] [IsCMField B] [IsCyclotomicExtension {p} ℚ B],
      VariableQuotient.NoInvertedClasses q B

theorem iff_odd {q : ℕ} [hq : Fact q.Prime] (large : 2<p) (small : p≤47)
    (lt : p<q) : Pass p q ↔ Odd (orderOf (q:ZMod p)) := by
  have odd := hq.out.odd_of_ne_two (large.trans lt).ne'
  have three : q≠3 := by omega
  have joint := VariableOrbitJacobiAxisClassify.joint large small lt.ne odd rfl
  constructor
  · rintro ⟨_,_,_,_,_,a,b,_⟩
    exact (joint.mp ⟨a,b⟩).1
  intro d
  obtain ⟨a,b⟩ := joint.mpr ⟨d,fun _ => three,fun _ => three⟩
  obtain ⟨W,test⟩ := VariableOrbitJacobiAxisDenominator.certificate large small lt.ne odd rfl d
    (fun _ => three)
  have cop : q.Coprime (p-1) := hq.out.coprime_iff_not_dvd.mpr (fun dv => by
    have := Nat.le_of_dvd (by omega : 0<p-1) dv
    omega)
  refine ⟨hq,lt,odd,cop,⟨W,test⟩,a,b,?_⟩
  intro B _ _ _ _
  exact VariableOrbitClassInput.of_inverse (IsCyclotomicExtension.zeta_spec p ℚ B) large odd test

theorem progression (large : 2<p) (small : p≤47) {a : ZMod p} (unit : IsUnit a)
    (odd : Odd (orderOf a)) : {q : ℕ | (q:ZMod p)=a ∧ Pass p q}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨q,gt,hq,eq⟩ := Nat.forall_exists_prime_gt_and_eq_mod unit (max n p)
  let _ : Fact q.Prime := ⟨hq⟩
  exact ⟨q,⟨eq,(iff_odd large small (lt_of_le_of_lt (le_max_right _ _) gt)).mpr
    (by rw [eq]; exact odd)⟩,lt_of_le_of_lt (le_max_left _ _) gt⟩

theorem infinite (large : 2<p) (small : p≤47) : {q : ℕ | Pass p q}.Infinite := by
  have inf := progression large small (a:=1) isUnit_one (by rw [orderOf_one]; exact odd_one)
  have sub : {q : ℕ | (q:ZMod p)=1 ∧ Pass p q} ⊆ {q : ℕ | Pass p q} := by
    intro q h
    exact h.2
  exact Set.Infinite.mono sub inf

#print axioms iff_odd
#print axioms progression
#print axioms infinite

end
end Proofs.Beal.VariableOrbitJacobiInfinite
