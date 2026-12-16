module

public import Proofs.Beal.VariableOrbitRankRationalRoots
public import Proofs.Beal.VariableOrbitRankCharts
import Mathlib.Tactic

/-! # Rational diagonal inputs to the rank obstruction

Use any conductor scale satisfying the simultaneous power equations.
The four projected conjugates live on a single curve. At every small
embedding their roots lie in the Frobenius norm kernel, and evaluation
at place one realizes the four required readings. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRationalInputs
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableAmbient VariableIntegral
open VariableRealFactor (O quadratic delta)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitRankRationalRoots (loc read roots)
open VariableOrbitRankRational (labels value)
open VariableOrbitRankRationalWitt (coeff)
open VariableOrbitRankCharts (Inputs)
open VariableOrbitRankLeading (Reads)
open VariableOrbitRankDifference (gap)
open VariableOrbitProjectResidue (red)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {β : E} [IsDedekindDomain (Cover q (β^2))]
    [∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((small E h hw t β)^2))]
    {a b u : ℤ} {e k : ℕ} {y : O B} (ne : β≠0) (scale : 2*β=(p:E)^(e+k))
    (large : 7≤q) (big : 32<p) (ab : IsCoprime a b) (sum : a+b=(p:ℤ)^e*u^q)
    (depth : (q:ℤ)^2 ∣ a-b)
    (factor : (p:O B)^(2*k)*quadratic hv a b = (4-delta hv)*y^q)

include ord large big ab sum factor

theorem four {m : ℕ} {d : ℤ} (hm : 2 ≤ m) (ns : ¬ (q:ℤ) ∣ a+b)
    (eq : a-b=(q:ℤ)^m*d) (j : Fin 4) :
    ∃ x y, loc E h hw gen scale x=y^(q^(m-1)) ∧
      Reads q (red q K) (1-xiOrder q K) (read E h hw ne scale y 1)
        (gap q (coeff q K d (a+b)) (value w (labels p j))) := by
  have hi := VariableOrbitRankRationalPoints.nonzero big j
  have pt := VariableOrbitRankRationalPoints.setup E h gen hv ho.out ab sum ns scale ne factor hi
  obtain ⟨x,y,power,signal⟩ := roots E h hw ord gen ne scale large hm ns eq hi pt
  exact ⟨x,y,power,by simpa only [Units.val_one,one_mul] using signal 1⟩

include depth in
theorem inputs :
    Inputs (p:=p) (q:=q) (A:=(ZMod p)ˣ → PowerClasses q (T q K)) w (loc E h hw gen scale) (read E h hw ne scale) := by
  obtain ⟨ns,m,d,hm,eq,nd⟩ := VariableOrbitProjectDepth.extract h.odd (by omega) ab sum depth
  refine ⟨m-1,coeff q K d (a+b),VariableOrbitRankRationalWitt.nonzero q K large nd ns,
    Or.inr (Or.inr (Or.inr ?_))⟩
  exact ⟨Pi.evalMonoidHom _ 1,four E h hv hw ord gen ne scale large big ab sum factor hm ns eq⟩

#print axioms four
#print axioms inputs

end
end Proofs.Beal.VariableOrbitRankRationalInputs
