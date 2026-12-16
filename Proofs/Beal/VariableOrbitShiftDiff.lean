module

public import Proofs.Beal.VariableOrbitShiftTangent
public import Proofs.Beal.VariableSplitAssembly
public import Proofs.Beal.VariableOrbitRayTrace
import Mathlib.Tactic

/-! # Adding the displacements of two opposite shifts

Each point is divided relative to the same center, with a common
prime-field multiplier and the indicated shift inside the trace.
A visible disk then reads the product using the shifted profile.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftDiff
open VariableWitt VariableAmbient VariableLocalization
open VariableCusp VariableCover VariableCharacter
open VariableSplitWitt (disk Shift)
open VariableSplitWittDisk
open VariableOrbitRayOrbitSum (phase primitive)
open VariableOrbitShiftTangent (traced)
open VariableSplitAssembly (generator reads)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
variable (h : VariableAwayFields.Range p q) (odd : Odd q) (hw : IsPrimitiveRoot w p)
variable {M : Type*} [Field M] [Finite M] [CharP M q] (i : K →+* M)
variable [Fact (Odd q)]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "Dg" => Reads q (ρ q M) (incl q M)
local notation "G" => ClassGroup (Cover q (localCurve p q Branch.axis (i w)))

section
variable [IsDedekindDomain (Cover q (localCurve p q .axis (i w)))]

/-- Division of one point relative to the axis center. -/
def Single (a : Q) (m : ℕ) (j : P) (Y : G) : Prop :=
  let hi := hw.map_of_injective i.injective
  ∃ (A : G) (x : M), Y = A^(q^m:ℕ) ∧ Dg (χ h .axis odd hi A) x ∧
    x^(Nat.card K) - x = -(2*shift q (ρ q M (disk h .axis odd hi).E)) *
      i (algebraMap Q K (Algebra.trace Q K (algebraMap Q K a * phase w j ^ q *
        VariableOrbitRaySevenBranch.target h .axis odd hw)))

/-- The class specialized from the global field is the product of
the two point differences. -/
def Pair (a : Q) (m : ℕ) (j : P) (D : G) : Prop :=
  ∃ Y Y' : G, D = Y * Y' ∧ Single h odd hw i a m j Y ∧ Single h odd hw i a m (-j) Y'
end

theorem division (d : (ZMod p)ˣ) [IsDedekindDomain
    (Cover q (localCurve p q .axis (i (phase w (d:P)))))]
    {a : Q} {m : ℕ} {j : P}
    {D : ClassGroup (Cover q (localCurve p q .axis (i (phase w (d:P)))))}
    (pair : Pair h odd (primitive hw d.ne_zero) i a m j D)
    (visible : Shift h .axis odd (primitive hw d.ne_zero)) :
    let hi := (primitive hw d.ne_zero).map_of_injective i.injective
    ∃ A : ClassGroup (Cover q (localCurve p q .axis (i (phase w (d:P))))),
      D = A^(q^m:ℕ) ∧ ∃ s x : M, Dg (χ h .axis odd hi (generator h .axis odd hi)) s ∧
        Dg (χ h .axis odd hi A) x ∧ s≠0 ∧
        x^(Nat.card K)-x = -s*i (algebraMap Q K (a*2 * traced q w j (d:P))) := by
  intro hi
  obtain ⟨Y,Y',val,⟨A,x,vx,rx,dx⟩,⟨B,y,vy,ry,dy⟩⟩ := pair
  refine ⟨A*B,by rw [mul_pow,val,vx,vy],_,x+y,reads h .axis odd hi,?_,?_,?_⟩
  · rw [map_mul]
    exact rx.mul ry
  · have two : (2:M) ≠ 0 := by
      simpa using (CharP.cast_eq_zero_iff M q 2).not.mpr
        (hq.out.coprime_iff_not_dvd.mp odd.coprime_two_right)
    exact mul_ne_zero two (Shift.map h .axis odd (primitive hw d.ne_zero) visible i)
  · have size := VariableOrbitRayTrace.size (q:=q) (K:=K)
    have eq : (x+y)^(Nat.card K) = x^(Nat.card K) + y^(Nat.card K) := by
      rw [size,← iterateFrobenius_def,← iterateFrobenius_def,← iterateFrobenius_def,map_add]
    rw [eq,add_sub_add_comm,dx,dy,←mul_add,←map_add,←map_add,
      VariableOrbitShiftTangent.scaled h odd hw j d a]

#print axioms Single
#print axioms Pair
#print axioms division
end
end Proofs.Beal.VariableOrbitShiftDiff
