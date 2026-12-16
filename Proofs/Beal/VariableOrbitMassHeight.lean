module

public import Proofs.Beal.VariableOrbitMassCircle
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-! # Resultant height charged to the number of roots of the left factor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassHeight
noncomputable section
set_option maxHeartbeats 1200000

open Polynomial
open VariableOrbitMassIntegral (F)

private theorem product (s : Multiset ℂ) (f : ℂ → ℂ) {B : ℝ} (nn : 0 ≤ B)
    (h : ∀ z ∈ s, ‖f z‖ ≤ B) : ‖(s.map f).prod‖ ≤ B^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul (h z (Multiset.mem_cons_self ..))
      (ih fun w hw => h w (Multiset.mem_cons_of_mem hw)) (norm_nonneg _) nn

variable {p n L d : ℕ} [NeZero p]

/-- Multiplicities are counted, with no separability or irreducibility requirement. -/
theorem monic (g : (ZMod p)ˣ) (hn : 0<n) (large : max p n ≤ L)
    {f : ℤ[X]} (hf : f.Monic)
    (roots : ∀ z : ℂ, (f.map (Int.castRingHom ℂ)).eval z = 0 → ‖z‖ ≤ 1) :
    (resultant f (F g n)).natAbs ≤ L^((4*n+1)*f.natDegree) := by
  let φ := Int.castRingHom ℂ
  have dm (w : ℤ[X]) : (w.map φ).natDegree = w.natDegree :=
    natDegree_map_eq_of_injective (show Function.Injective φ from Int.cast_injective) w
  have sp := IsAlgClosed.splits (f.map φ)
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [←VariableOrbitMassCircle.abs,Nat.cast_pow,pow_mul]
  change ‖φ (resultant f (F g n))‖ ≤ _
  rw [←resultant_map_map,←dm f,resultant_eq_prod_eval _ _ _ (dm _).le sp,
    (hf.map φ).leadingCoeff,one_pow,one_mul,sp.natDegree_eq_card_roots]
  apply product _ _ (by positivity)
  intro z hz
  exact VariableOrbitMassCircle.bound g hn large
    (roots z ((mem_roots (hf.map φ).ne_zero).mp hz))

theorem bound (g : (ZMod p)ˣ) (hn : 0<n) (hd : 0<d) (large : max p n ≤ L) :
    (resultant (X^d+1) (F g n)).natAbs ≤ L^((4*n+1)*d) := by
  have h : (X^d+1 : ℤ[X]).Monic := by
    simpa only [C_1] using monic_X_pow_add_C (1:ℤ) hd.ne'
  have deg : (X^d+1 : ℤ[X]).natDegree = d := by rw [←C_1,natDegree_X_pow_add_C]
  refine (monic g hn large h ?_).trans_eq (by rw [deg])
  intro z hz
  simp only [Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_one,
    eval_add,eval_pow,eval_X,eval_one] at hz
  have e : z^d = -1 := eq_neg_of_add_eq_zero_left hz
  apply le_of_eq
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hd.ne').mp
  rw [←norm_pow,e,norm_neg,norm_one,one_pow]

#print axioms monic
#print axioms bound

end
end Proofs.Beal.VariableOrbitMassHeight
