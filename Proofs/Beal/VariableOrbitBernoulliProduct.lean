module

public import Proofs.Beal.VariableOrbitBernoulliCirculant
public import Proofs.Beal.VariableOrbitBernoulliSign
import Mathlib.Tactic

/-! # Product of all signed odd Bernoulli coordinates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliProduct
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
open Finset Polynomial
open VariableOrbitProgressionDeterminant (D size)
open VariableOrbitProgressionFourier (short)
open VariableOrbitProgressionTwist (moment)
open VariableOrbitSafeIntervals (window symbol)
open VariableOrbitSafeParity (signed)
open VariableOrbitGeneralIntervals (sign)
open VariableOrbitBernoulliFinite (row)
variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "F" => ZMod q
local notation "m" => ((q-1)/2)

theorem intervals (p : ℕ) [Fact p.Prime] (odd : Odd q) {g : ZMod q}
    (hg : IsPrimitiveRoot g (q-1)) :
    (∏ j ∈ range m, (short p g).eval ((g^2)^j)) = (D p odd g : F) := by
  let := size odd
  have split : q-1=2*m := by obtain ⟨a,ha⟩ := odd; omega
  have h := IsPrimitiveRoot.pow (Nat.sub_pos_of_lt hq.out.one_lt) hg split
  have e : (Matrix.circulant (fun i : ZMod m =>
      (window q p (g^i.val).val : F))).det = (D p odd g : F) := by
    change _ = Int.castRingHom F (Matrix.circulant
      (fun i : ZMod m => window q p (g^i.val).val)).det
    rw [RingHom.map_det]
    rfl
  rw [←e,VariableOrbitBernoulliCirculant.product h
    (fun i => (window q p (g^i).val : F))]
  simp only [short,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

theorem powers {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (∏ i ∈ range n, (-x)^(2*i)) = x^(n*(n-1)) := by
  have triangle : (∑ i ∈ range n, 2*i) = n*(n-1) := by
    rw [←mul_sum, mul_comm, sum_range_id_mul_two]
  rw [←triangle, Finset.prod_pow_eq_pow_sum]
  simp only [Even.neg_pow (show Even (∑ i ∈ range n, 2*i) from
    ⟨∑ i ∈ range n, i, by rw [←mul_sum,two_mul]⟩)]

variable (ne : p≠q) (safe : p=2*r+1) (ro : Odd r) (odd : Odd q)
    {g : ZMod q} (hg : IsPrimitiveRoot g (q-1))

include safe in
theorem character (ne : p≠q) : sign r ne = (legendreSym p q : F) := by
  rw [sign,symbol safe,legendreSym,legendreSym,Int.cast_natCast,Int.cast_natCast,
    ZMod.natCast_zmod_val]
  rfl

include ne safe ro odd hg

theorem moments :
    (∏ j ∈ range m, moment p q (2*j)) = 2^m * (D p odd g : F) := by
  simp only [VariableOrbitGeneralWindow.evaluate ne safe ro odd hg, prod_mul_distrib,
    prod_const, card_range, intervals p odd hg]

theorem product :
    (∏ j ∈ range m, signed r (row p q (2*j+1))) =
      (2 * (legendreSym p q : F))^m * (p:F)^(m*(m-1)) * (D p odd g : F) := by
  simp only [VariableOrbitBernoulliSign.formula ne safe ro odd, Nat.add_sub_cancel,
    prod_mul_distrib, prod_const, card_range, moments ne safe ro odd hg, powers,
    character safe ne, mul_pow]
  ring

#print axioms intervals
#print axioms powers
#print axioms moments
#print axioms product

end
end Proofs.Beal.VariableOrbitBernoulliProduct
