module

public import Proofs.Beal.VariableOrbitCMResidue
import Mathlib.Tactic

/-! # The right-prime part of the relative class numerator -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMNumerator
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField
open VariableAwayFields (Range)
open VariableOrbitRankSubfield (F θ₀)
open VariableOrbitRankCriterion (D realField)
open scoped VariableOrbitCMField

/-- Removing common factors does not require a denominator prime to q. -/
theorem reduce {q x y a b u v d : ℕ} (hy : 0 < y) (hb : 0 < b) (hd : d ≠ 0)
    (hu : q.Coprime u) (hv : q.Coprime v)
    (eq : x^d * b * u^d = y^d * a * v^d) (k : ℕ) :
    q^k ∣ x / x.gcd y ↔ q^(d*k) ∣ a / a.gcd b := by
  have xy := Nat.gcd_pos_of_pos_right x hy
  have ab := Nat.gcd_pos_of_pos_right a hb
  have rel : (b / a.gcd b) * ((x / x.gcd y)^d * u^d) =
      (y / x.gcd y)^d * ((a / a.gcd b) * v^d) := by
    apply Nat.eq_of_mul_eq_mul_left (mul_pos (pow_pos xy d) ab)
    calc
      _ = (x / x.gcd y * x.gcd y)^d * (b / a.gcd b * a.gcd b) * u^d := by ring
      _ = (y / x.gcd y * x.gcd y)^d * (a / a.gcd b * a.gcd b) * v^d := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
          Nat.div_mul_cancel (Nat.gcd_dvd_right _ _), Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),eq]
      _ = _ := by ring
  rw [mul_comm d k, pow_mul, ← Nat.pow_dvd_pow_iff hd]
  constructor
  · intro h
    apply ((hv.pow_left k).pow d d).dvd_of_dvd_mul_right
    apply dvd_trans h
    apply ((Nat.coprime_div_gcd_div_gcd xy).pow d d).dvd_of_dvd_mul_left
    rw [← rel]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · intro h
    apply ((hu.pow_left k).pow d d).dvd_of_dvd_mul_right
    apply dvd_trans h
    apply (Nat.coprime_div_gcd_div_gcd ab).dvd_of_dvd_mul_left
    rw [rel]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

private theorem clear {x y a b u v d : ℕ} {B : ℝ} (hb : 0<b)
    (eq : (u:ℝ)*x = y*B*v) (e : B^d = (a:ℝ)/b) :
    x^d * b * u^d = y^d * a * v^d := by
  have raised := congrArg (fun t : ℝ => t^d) eq
  simp only [mul_pow,e] at raised
  have bpos : 0 < (b:ℝ) := by exact_mod_cast hb
  field_simp at raised
  exact_mod_cast (show (x:ℝ)^d * b * (u:ℝ)^d = (y:ℝ)^d * a * (v:ℝ)^d by linarith only [raised])

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)
variable [ho : Fact (Odd q)]
include ho

theorem criterion_pow {B : ℝ} {a b d : ℕ} (pos : 0<b) (hd : d ≠ 0)
    (e : Real.sqrt (|(discr (F E h) : ℝ)| / |(discr (D E h) : ℝ)|) *
      dedekindZeta_residue (F E h) =
      dedekindZeta_residue (D E h) * Real.pi ^ ((p-1)*(q-1)/4) * B)
    (rat : B^d = (a:ℝ)/b) (k : ℕ) :
    q^k ∣ VariableOrbitRankCriterion.numerator E h ↔ q^(d*k) ∣ a / Nat.gcd a b := by
  have he : ((2^((p-1)*(q-1)/4) : ℕ) : ℝ) * classNumber (F E h) =
      (classNumber (D E h):ℝ) * B *
      ((Units.torsionOrder (F E h) * IsCMField.indexRealUnits (F E h) : ℕ) : ℝ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,← mul_assoc]
    exact VariableOrbitCMResidue.formula E h e
  exact reduce (classNumber_pos (D E h)) pos hd (ho.out.coprime_two_right.pow_right _)
    ((VariableOrbitCMTorsion.coprime E h).mul_right (VariableOrbitCMTorsion.index E h))
    (clear pos he rat) k

theorem criterion {a b : ℕ} (pos : 0<b)
    (e : Real.sqrt (|(discr (F E h) : ℝ)| / |(discr (D E h) : ℝ)|) *
      dedekindZeta_residue (F E h) =
      dedekindZeta_residue (D E h) * Real.pi ^ ((p-1)*(q-1)/4) * ((a:ℝ)/b)) (k : ℕ) :
    q^k ∣ VariableOrbitRankCriterion.numerator E h ↔ q^k ∣ a / Nat.gcd a b := by
  simpa only [one_mul] using criterion_pow E h pos one_ne_zero e (pow_one _) k

theorem criterion_sq {B : ℝ} {a b : ℕ} (pos : 0<b)
    (e : Real.sqrt (|(discr (F E h) : ℝ)| / |(discr (D E h) : ℝ)|) *
      dedekindZeta_residue (F E h) =
      dedekindZeta_residue (D E h) * Real.pi ^ ((p-1)*(q-1)/4) * B)
    (sq : B^2 = (a:ℝ)/b) (k : ℕ) :
    q^k ∣ VariableOrbitRankCriterion.numerator E h ↔ q^(2*k) ∣ a / Nat.gcd a b :=
  criterion_pow E h pos (by decide : 2 ≠ (0:ℕ)) e sq k

#print axioms reduce
#print axioms criterion_pow
#print axioms criterion
#print axioms criterion_sq

end
end Proofs.Beal.VariableOrbitCMNumerator
