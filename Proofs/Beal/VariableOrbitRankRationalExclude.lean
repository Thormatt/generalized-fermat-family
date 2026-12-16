module

public import Proofs.Beal.VariableOrbitRankRationalGeometry
public import Proofs.Beal.VariableOrbitRankRationalInputs
public import Proofs.Beal.VariableOrbitRankCriterion
import Mathlib.Tactic

/-! # The rank-one obstruction for the positive diagonal -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRationalExclude
noncomputable section
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableAmbient
open VariableOrbitRayTraceBranch (small)
open VariableOrbitRankRationalData (data)
open VariableOrbitRankRationalGeometry (geometry global_zero)
open VariableOrbitRankRationalLocal (power ann)
open VariableOrbitRankAudit (count audit)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitJacobiLinear (Certificate)
open VariableRealFactor (O quadratic delta)

variable {p q : ℕ} [hp : Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (laws : Laws) (big : 32<p) (large : 7≤q)
    {witness : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) witness)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
    (cop : q.Coprime (orderOf (q:ZMod p)))
local notation "sm" => small E h hw

include E ho hv hw ord gen laws big large base degree size cop

theorem exclude (rank : count E h ≤ q)
    {a b u : ℤ} {e k : ℕ} {y : O B} (ab : IsCoprime a b)
    (sum : a+b=(p:ℤ)^e*u^q) (depth : (q:ℤ)^2 ∣ a-b)
    (factor : (p:O B)^(2*k)*quadratic hv a b = (4-delta hv)*y^q) : False := by
  let β : E := (p:E)^(e+k)/2
  have scale : 2*β=(p:E)^(e+k) := by unfold β; ring
  have ne : β≠0 := div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)) (by norm_num)
  let _ : IsDedekindDomain (Cover q (β^2)) := cover_dedekind q (pow_ne_zero _ ne)
  let _ : ∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((sm t β)^2)) :=
    fun t => cover_dedekind q (pow_ne_zero _ ((map_ne_zero (sm t)).mpr ne))
  have geo := geometry E h hv hw ord gen ne scale base cop
  have audit' := audit (A:=(ZMod p)ˣ → PowerClasses q (T q K)) E h hw ord (RingHom.id K)
    gen (data E h hw gen ne scale)
    laws geo (VariableOrbitRankRationalRoots.read E h hw ne scale) (power E h hw ord ne scale cop)
    VariableOrbitRankRationalRestrict.divide
    (global_zero E h hv hw gen ne scale base) (ann E h hw ne scale)
  have pts := VariableOrbitRankRationalInputs.inputs E h hv hw ord gen ne scale
    large big ab sum depth factor
  exact (not_lt_of_ge rank) (audit'.2.2 big (by omega) base degree size pts)

theorem numerator (test : ¬ q^2 ∣ VariableOrbitRankCriterion.numerator E h)
    {a b u : ℤ} {e k : ℕ} {y : O B} (ab : IsCoprime a b)
    (sum : a+b=(p:ℤ)^e*u^q) (depth : (q:ℤ)^2 ∣ a-b)
    (factor : (p:O B)^(2*k)*quadratic hv a b = (4-delta hv)*y^q) : False :=
  exclude E h hv hw ord gen laws big large base degree size cop
    (VariableOrbitRankCriterion.bound E h test) ab sum depth factor

#print axioms exclude
#print axioms numerator

end
end Proofs.Beal.VariableOrbitRankRationalExclude
