module

public import Proofs.Beal.VariableOrbitRaySevenBranch
public import Proofs.Beal.VariableOrbitRayAxisOrbit
import Mathlib.Tactic

/-! # Tangent trace for a conjugate pair of shifted axis points

The tame root defining the global axis maps to the q-th power of
the residue label. Both shifts therefore enter inside the trace
with that extra Frobenius.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftTangent
open VariableOrbitRayOrbitSum (phase primitive add)
open VariableOrbitRayAxisOrbit (target)
open VariableOrbitRayWildAxis (delta ray)
noncomputable section
set_option maxHeartbeats 900000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
  {K : Type*} [Field K] [Finite K] {w : K}

def traced (q : ℕ) [Fact q.Prime] [Algebra (ZMod q) K] (w : K) (h i : ZMod p) :=
  Algebra.trace (ZMod q) K
    ((phase (phase w i) h ^ q + phase (phase w i) (-h) ^ q) * target q (phase w i))

variable [Algebra (ZMod q) K]

omit [Finite K] [Algebra (ZMod q) K] in
theorem opposite (hw : IsPrimitiveRoot w p) (i : ZMod p) :
    phase w (-i) = (phase w i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← add hw.pow_eq_one]
  simp [phase]

omit [Finite K] [Algebra (ZMod q) K] in
theorem anti_target (q : ℕ) {x : K} (nx : x ≠ 0) :
    target q x⁻¹ = -target q x := by
  have e : ray x⁻¹ = -ray x := by
    rw [ray,ray,← one_div x]
    by_cases h : x = 1
    · simp [h]
    field_simp
    ring
  rw [target,target,e,delta,delta,inv_inv,add_comm x⁻¹,mul_neg]

omit [Finite K] in
theorem anti (hw : IsPrimitiveRoot w p) (h i : ZMod p) :
    traced q w h (-i) = -traced q w h i := by
  have nz : phase w i ≠ 0 := pow_ne_zero _ (hw.ne_zero hp.out.ne_zero)
  have flip (u : ZMod p) : phase (phase w (-i)) u = phase (phase w i) (-u) := by
    rw [← VariableOrbitRayOrbitSum.mul hw.pow_eq_one,
      ← VariableOrbitRayOrbitSum.mul hw.pow_eq_one,neg_mul,mul_neg]
  rw [traced,traced,flip,flip,neg_neg,opposite hw i,anti_target q nz,
    add_comm, mul_neg, map_neg]

omit [Finite K] in
theorem even (h i : ZMod p) : traced q w (-h) i = traced q w h i := by
  rw [traced,traced,neg_neg,add_comm]

theorem scaled [CharP K q] (range : VariableAwayFields.Range p q) (odd : Odd q)
    (hw : IsPrimitiveRoot w p) (h : ZMod p) (i : (ZMod p)ˣ) (a : ZMod q) :
    let z := phase w (i:ZMod p)
    let v := VariableOrbitRaySevenBranch.target range .axis odd (primitive hw i.ne_zero)
    Algebra.trace (ZMod q) K (algebraMap (ZMod q) K a * phase z h ^ q * v) +
      Algebra.trace (ZMod q) K (algebraMap (ZMod q) K a * phase z (-h) ^ q * v) =
      (a*2) * traced q w h (i:ZMod p) := by
  dsimp only
  rw [← map_add,VariableOrbitRaySevenBranch.formula,traced,
    ← smul_eq_mul (a*2),← map_smul,Algebra.smul_def]
  congr 1
  rw [map_mul (algebraMap (ZMod q) K) a 2]
  simp only [VariableOrbitRayBranch.scale,VariableOrbitRaySevenBranch.core,target]
  ring

#print axioms anti
#print axioms scaled

end
end Proofs.Beal.VariableOrbitShiftTangent
