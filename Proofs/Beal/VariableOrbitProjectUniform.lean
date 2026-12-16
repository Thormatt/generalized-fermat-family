module

public import Proofs.Beal.VariableOrbitProjectDiagonal
public import Proofs.Beal.VariableOrbitProjectWittPoint
public import Proofs.Beal.VariableOrbitProjectTwistPlaces
import Mathlib.Tactic

/-! # Exclusion of simultaneous powers at all conductor scales under the mixed class certificates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectUniform
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableOrbitCompositeKill (Table)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (recip : VariableOrbitRayReciprocity.Principal) (detect : VariableOrbitArtinDetect.Detect)

open VariableOrbitProjectTwistGlobal (square fixed localScale)
open VariableRealFactor (O quadratic delta)
open VariableOrbitProjectSymmetry (liftReal)
local notation "sm" => VariableOrbitRayTraceBranch.small E h hw
local notation "Φ" => VariableOrbitWittInclude.ext q (frobenius K q)
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 130000

include E ho hv hw ord gen recip detect in
theorem exclude (base : VariableQuotient.NoInvertedClasses q B) (table : Table h.ne.symm)
    (large : 7≤q) (deg : 1<orderOf (q:ZMod p)) (cop : q.Coprime (orderOf (q:ZMod p)))
    {a b u : ℤ} {e k : ℕ} {y : O B} (ab : IsCoprime a b)
    (sum : a+b=(p:ℤ)^e*u^q) (depth : (q:ℤ)^2 ∣ a-b)
    (factor : (p:O B)^(2*k)*quadratic hv a b = (4-delta hv)*y^q) : False := by
  obtain ⟨ns,m,c,hm,eq,nc⟩ := VariableOrbitProjectDepth.extract h.odd (by omega) ab sum depth
  let β : E := (p:E)^(e+k)/2
  have scale : 2*β=(p:E)^(e+k) := by unfold β;ring
  have ne : β≠0 := div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)) (by norm_num)
  let _ : IsDedekindDomain (Cover q (β^2)) := cover_dedekind q (pow_ne_zero _ ne)
  obtain ⟨pt,neg,fix⟩ := VariableOrbitProjectDiagonal.setup E h hv gen ho.out ab sum ns scale ne factor
  apply VariableOrbitProjectTwistPlaces.obstruction E h hv hw ord gen recip detect
    ne scale base table cop (m:=m-1) (pointIdealClass _ _ pt) neg fix
  intro t
  let _ := cover_dedekind q (pow_ne_zero 2 ((map_ne_zero (sm t)).mpr ne))
  exact VariableOrbitProjectWittPoint.lifts E h hw large deg nc ns hm eq ne pt t
    (fixed (localScale scale (sm t)) Φ) (square (localScale scale (sm t)) Φ)

#print axioms exclude

end
end Proofs.Beal.VariableOrbitProjectUniform
