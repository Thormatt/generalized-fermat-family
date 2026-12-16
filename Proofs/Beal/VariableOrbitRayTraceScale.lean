module

public import Proofs.Beal.VariableOrbitRaySevenBranch
public import Proofs.Beal.VariableOrbitRayParameter
public import Proofs.Beal.VariableOrbitRayAxisTest
public import Proofs.Beal.VariableOrbitRayOddInfinity
import Mathlib.Tactic

/-! # One prime-field multiplier for all residue traces -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceScale
open NumberField VariableRealFactor VariableSubstitution VariableCusp
open VariableAwayFields (Range)
open VariableOrbitRayCommon (scalar lead)
open VariableOrbitRayBranch (scale)
open VariableOrbitRaySevenBranch (target core)
open VariableOrbitRayOrbitSum (phase primitive)
open VariableOrbitRayObstruction (Relations)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] {w : K}

/-- The profile retains the full axis factor inside the trace. -/
def profile (q : ℕ) [Fact q.Prime] [Algebra (ZMod q) K] (br : Branch)
    (w : K) (j : ZMod p) : ZMod q :=
  match br with
  | .axis => VariableOrbitRayAxisOrbit.traced q w j
  | _ => VariableOrbitRayOrbitSum.traced q w j

/-- This multiplier only uses the global pair and branch. -/
def weight (p q : ℕ) [Fact q.Prime] (br : Branch) (a b : ℤ) : ZMod q :=
  scalar p q br a b * scale p q br

theorem explicit (ne : q ≠ p) (odd : Odd q) (br : Branch) (a b : ℤ) :
    weight p q br a b =
      if br=.axis then 2*((a:ZMod q)-b)*lead q (a*b)/((a:ZMod q)+b)^3
      else lead q (a+b)/((a:ZMod q)-b) :=
  VariableOrbitRayParameter.scaled ne odd br a b

theorem weight_ne {B : Type*} [Field B] [NumberField B] {v : B}
    {hv : IsPrimitiveRoot v p} {a b : ℤ} {br : Branch} {P P₀ : Option (F B × F B)}
    (h : Range p q) (odd : Odd q) (global : Global hv q a b br P P₀) :
    weight p q br a b ≠ 0 := by
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := odd; omega
  exact mul_ne_zero (VariableOrbitRayParameter.nonzero global hg h.ne)
    (VariableOrbitRayBranch.scale_ne h br odd)

variable [Algebra (ZMod q) K]

omit hp in
theorem trace_core (br : Branch) (j : ZMod p) :
    Algebra.trace (ZMod q) K (core q br (phase w j)) = profile q br w j := by
  cases br <;> rfl

theorem scaled [CharP K q] (h : Range p q) (br : Branch) (odd : Odd q)
    (hw : IsPrimitiveRoot w p) (d : (ZMod p)ˣ) (a b : ℤ) :
    scalar p q br a b * Algebra.trace (ZMod q) K
      (target h br odd (primitive hw d.ne_zero)) =
    weight p q br a b * profile q br w (d:ZMod p) := by
  rw [VariableOrbitRaySevenBranch.formula,←Algebra.smul_def,map_smul,
    smul_eq_mul,trace_core,←mul_assoc,weight]

theorem infinity (hw : IsPrimitiveRoot w p) (large : 2<p) (lt : p<q)
    (odd : Odd (Module.finrank (ZMod q) K)) (short : Module.finrank (ZMod q) K<q)
    {br : Branch} (off : br≠.axis) :
    ¬Relations (profile (p:=p) q br w) := by
  have bad := VariableOrbitRayOddInfinity.obstruction hw large lt odd short
  cases br with
  | axis => exact (off rfl).elim
  | _ => exact bad

theorem axis (hw : IsPrimitiveRoot w p) {r n : ℕ}
    (hr : VariableOrbitRayAxisLaurent.short q r p) (deg : Module.finrank (ZMod q) K=n)
    {b : ZMod p} (test : ¬ (q:ℤ) ∣ VariableOrbitRayAxisRows.row p r n (q:ZMod p) b) :
    ¬Relations (profile (p:=p) q .axis w) :=
  VariableOrbitRayAxisTest.obstruction hw hr deg test

#print axioms explicit
#print axioms weight_ne
#print axioms scaled
#print axioms infinity
#print axioms axis

end
end Proofs.Beal.VariableOrbitRayTraceScale
