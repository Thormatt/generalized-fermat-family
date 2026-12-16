module

public import Proofs.Beal.VariableOrbitCMFormula
public import Proofs.Beal.VariableOrbitCMWeights
public import Proofs.Beal.VariableOrbitCMProjection
import Mathlib.Tactic

/-! # An integral determinant gives the exact q-adic valuation of the relative numerator -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMDeterminant
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableAwayFields (Range)
open VariableOrbitRankSubfield (F)
open VariableOrbitRankCriterion (D numerator)
open VariableOrbitCMSelection (selected)
open VariableOrbitZeta (primitiveL)
open VariableOrbitParity (primitiveBernoulli)
open scoped Classical VariableOrbitCMField
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 9500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)

open VariableOrbitCMFloor (t)
open VariableOrbitCMPure (s)
open VariableOrbitCMProjection (matrix)
open Finset

/-- An integer depending only on the two primes. -/
def delta : ℤ := (matrix h (t q) (s p)).det

def scale (p q : ℕ) : ℕ := 4^((p*q).totient) * ((q-1)*p)^((p-1)*(q-1)/4)

variable [ho : Fact (Odd q)]
include ho

theorem integral : (delta h : ℂ) =
    (scale p q : ℂ) * ∏ χ ∈ selected h, primitiveBernoulli χ := by
  rw [delta,VariableOrbitCMProjection.det,scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_sub hq.out.one_le,Nat.cast_one,Nat.cast_ofNat,
    ←VariableOrbitCMOddCard.card h,mul_assoc,←prod_const,←prod_mul_distrib]
  exact congrArg _ (prod_congr rfl (fun χ hc => VariableOrbitCMWeights.main h χ hc))

omit ho in
theorem positive : 0 < scale p q := by
  have := hp.out.pos
  have : 0<q-1 := Nat.sub_pos_of_lt hq.out.one_lt
  unfold scale
  positivity

include h in
theorem coprime : q.Coprime (scale p q) := by
  have two : q.Coprime 2 := (ho.out.coprime_two_left).symm
  have four : q.Coprime 4 := two.mul_right two
  have pred : q.Coprime (q-1) :=
    (Nat.coprime_self_sub_right hq.out.one_le).mpr (Nat.coprime_one_right _)
  exact (four.pow_right _).mul_right
    ((pred.mul_right ((Nat.coprime_primes hq.out hp.out).mpr h.ne)).pow_right _)

theorem value : (∏ χ ∈ selected h, ‖primitiveBernoulli χ‖) =
    ((delta h).natAbs:ℝ) / scale p q := by
  have eq := congrArg norm (integral h)
  rw [Complex.norm_intCast,norm_mul,Complex.norm_natCast,norm_prod] at eq
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (positive (p:=p) (q:=q)).ne')).mpr
  rw [mul_comm,←eq,Nat.cast_natAbs,Int.cast_abs]

/-- The equivalence is unconditional and holds at every q-adic precision. -/
theorem criterion (k : ℕ) : q^k ∣ numerator E h ↔ q^k ∣ (delta h).natAbs := by
  rw [VariableOrbitCMFormula.criterion E h positive (value h) k]
  let a := (delta h).natAbs
  let d := a.gcd (scale p q)
  have cop : (q^k).Coprime d :=
    ((coprime h).pow_left k).of_dvd_right (Nat.gcd_dvd_right _ _)
  change q^k ∣ a/d ↔ q^k ∣ a
  exact ⟨fun u => dvd_trans u (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)),
    fun u => cop.dvd_of_dvd_mul_right (by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]; exact u)⟩

#print axioms integral
#print axioms value
#print axioms criterion

end
end Proofs.Beal.VariableOrbitCMDeterminant
