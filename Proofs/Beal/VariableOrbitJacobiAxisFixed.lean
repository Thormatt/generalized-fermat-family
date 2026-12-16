module

public import Proofs.Beal.VariableOrbitJacobiAxisNumerator
public import Proofs.Beal.VariableOrbitJacobiAxisTest
import Mathlib.Tactic

/-! # Finitely many possible exceptions for a residue class with a nonzero numerator -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisFixed
open VariableOrbitJacobiAxisNumerator (numerator formula)
open VariableOrbitJacobiAxisFold (score)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayTraceProfile (Axis)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {L : ℕ → ℕ}
    {a : ZMod p}
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ

theorem detects (ne : p≠q) (ord : orderOf (q:P)=d) (y : P) :
    score q d y=0 ↔ (q:ℤ) ∣ numerator d (q:P) y := by
  have pos : 0<d := ord ▸ Nat.pos_of_dvd_of_pos
    (VariableOrbitRayOddPeriod.period_dvd ne) (Nat.sub_pos_of_lt hp.out.one_lt)
  have : NeZero d := ⟨pos.ne'⟩
  have np : (p:Q)≠0 := (ZMod.natCast_eq_zero_iff p q).not.mpr
    (hq.out.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq.out hp.out).mpr ne.symm))
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,←formula (IsPrimitiveRoot.iff_orderOf.mpr ord),
    mul_eq_zero,or_iff_right np]

theorem criterion (ne : p≠q) (odd : Odd q) (ord : orderOf (q:P)=d)
    (test : Certificate q (-1:U) L) :
    Axis p q d ↔ ∃ y : P, ¬ (q:ℤ) ∣ numerator d (q:P) y := by
  rw [VariableOrbitJacobiAxisTest.criterion ne odd ord test]
  simp only [ne_eq,detects ne ord]

theorem divides (ne : p≠q) (odd : Odd q) (ord : orderOf a=d) (cls : (q:P)=a)
    (test : Certificate q (-1:U) L) (no : ¬Axis p q d) (y : P) :
    q ∣ (numerator d a y).natAbs := by
  subst a
  rw [criterion ne odd ord test] at no
  push Not at no
  exact Int.natCast_dvd.mp (no y)

theorem bound (ne : p≠q) (odd : Odd q) (ord : orderOf a=d) (cls : (q:P)=a)
    (test : Certificate q (-1:U) L) (no : ¬Axis p q d)
    {y : P} (nz : numerator d a y≠0) : q ≤ (numerator d a y).natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (divides ne odd ord cls test no y)

omit hq in
theorem finite (ord : orderOf a=d) {y : P} (nz : numerator d a y≠0) :
    Set.Finite {l : ℕ | Nat.Prime l ∧ p≠l ∧ Odd l ∧ (l:P)=a ∧
      (∃ W, Certificate l (-1:U) W) ∧ ¬Axis p l d} := by
  apply (Set.finite_le_nat (numerator d a y).natAbs).subset
  rintro l ⟨prime,ne,odd,cls,⟨W,test⟩,no⟩
  have : Fact l.Prime := ⟨prime⟩
  exact bound ne odd ord cls test no nz

#print axioms detects
#print axioms criterion
#print axioms divides
#print axioms bound
#print axioms finite
end
end Proofs.Beal.VariableOrbitJacobiAxisFixed
