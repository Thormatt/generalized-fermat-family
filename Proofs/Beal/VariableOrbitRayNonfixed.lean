module

public import Proofs.Beal.VariableOrbitRayTraceLine
public import Proofs.Beal.VariableOrbitRayTraceFixed
public import Proofs.Beal.VariableOrbitRayAction
import Mathlib.Tactic

/-! # The kernel of residue extension is entirely in tame weight one -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayNonfixed
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableAmbient VariableWitt VariableCover VariableLocalization VariableDetection
open VariableExclusion (powerClass)
open VariableOrbitWittAction (power power_root)
open VariableOrbitWittInclude (natural)
open VariableOrbitRayTraceFixed (fixed descend)
variable {q g : ℕ} [hq : Fact q.Prime]
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K]
    {M : Type} [Field M] [Finite M] [CharP M q] (i : K →+* M)
local notation "φ" => VariableOrbitWittInclude.ext q
  (iterateFrobenius M q (Module.finrank (ZMod q) K))
local notation "inc" => VariableOrbitWittInclude.ext q i
local notation "D" => T q K
local notation "R" => T q M

include i

theorem ratio (cop : g.Coprime q) {x : D} {y : R} (nz : x≠0) (e : inc x=y^q) :
    ∃ z : D, power q K g cop x / x^g = z^q := by
  have root : (φ y/y)^q=1 := by
    rw [div_pow,←map_pow,←e,VariableOrbitRayTraceFixed.fixed,div_self ((map_ne_zero_iff _ (inc).injective).mpr nz)]
  obtain ⟨a,_,ha⟩ := (ξ_primitive q M).eq_pow_of_pow_eq_one root
  have eig : power q M g cop (φ y/y)=(φ y/y)^g := by
    rw [←ha,map_pow,power_root,pow_right_comm]
  rw [map_div₀,←natural,div_pow] at eig
  have ny : y≠0 := by
    intro h
    rw [h,zero_pow hq.out.ne_zero] at e
    exact nz ((inc).map_eq_zero_iff.mp e)
  have inv : φ (power q M g cop y/y^g)=power q M g cop y/y^g := by
    rw [map_div₀,map_pow,div_eq_div_iff
      (pow_ne_zero g ((map_ne_zero_iff _ (φ).injective).mpr ny)) (pow_ne_zero g ny)]
    rw [div_eq_div_iff ((map_ne_zero_iff _ (power q M g cop).injective).mpr ny)
      (pow_ne_zero g ny),mul_comm ((φ y)^g)] at eig
    exact eig
  obtain ⟨z,hz⟩ := descend q i _ inv
  refine ⟨z,(inc).injective ?_⟩
  rw [map_div₀,natural,map_pow,map_pow,hz,div_pow,e,map_pow,pow_right_comm y q g]

theorem weight (cop : g.Coprime q) {x : PowerClasses q D}
    (kill : powerMap q inc x=1) : powerMap q (power q K g cop) x=x^g := by
  obtain ⟨v,rfl⟩ := VariableOrbitInflation.onto x
  obtain ⟨y,hy⟩ := (trivial_iff q (Units.map (inc).toMonoidHom v)).mp kill
  obtain ⟨z,hz⟩ := ratio i cop v.ne_zero hy
  apply div_eq_one.mp
  change powerClass q (Units.map (power q K g cop).toMonoidHom v) / powerClass q v^g=1
  rw [←map_pow]
  let a := Units.map (power q K g cop).toMonoidHom v
  have eq := (trivial_iff q (a/v^g)).mpr ⟨z,by
    rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val]
    exact hz⟩
  rw [map_div] at eq
  exact eq

#print axioms ratio
#print axioms weight

end
end Proofs.Beal.VariableOrbitRayNonfixed
