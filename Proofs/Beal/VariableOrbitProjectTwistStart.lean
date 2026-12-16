module

public import Proofs.Beal.VariableOrbitProjectTwistOrigin
public import Proofs.Beal.VariableOrbitProjectTwistPoint
import Mathlib.Tactic

/-! # The initial vector on a scaled split curve -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectTwistStart
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectDiskExist (abscissa equation residue)
open VariableOrbitProjectSimple (scale ramification)
open VariableOrbitProjectTerminal (start)
variable {R K k : Type*} [CommRing R] [IsDomain R] [Field K] [Field k]
    {g : ℕ} [hp : Fact (2*g+1).Prime] {ξ : R} {red : R →+* K}
    [IsAdicComplete (Ideal.span {1-ξ}) R]
    (surj : Function.Surjective red) (ker : ∀ a, red a=0 ↔ 1-ξ ∣ a)
    (hξ : IsPrimitiveRoot ξ (2*g+1)) (ι : R →+* k) (hi : Function.Injective ι)
    {β d : k} (hβ : β^2=d) (ne : β≠0) {b : k} (hb : b^(2*g+1) = -d)
    [IsDedekindDomain (VariableCover.Cover (2*g+1) d)]
local notation "π" => 1-ξ
local notation "X₀" => abscissa surj ker hξ
open VariableCover (Cover pointIdealClass powers)
open VariableOrbitProjectGeometric (on_curve simple)
open VariableOrbitProjectRelation (cl)
open VariableOrbitProjectTwistChart (chart)
local notation "J" => ClassGroup (Cover (2*g+1) d)
local notation "ch" => chart hξ ι hi hβ ne hb
open VariableOrbitProjectTwistPoint (P A)
local notation "p₀" => P surj ker hξ ι hi hβ ne hb
local notation "A₀" => A surj ker hξ ι hi hβ ne hb

theorem at_first (i : Fin g) (fi : i.val=0) (m : ℕ) (v : R) :
    let W := start g π (scale ξ g) m v
    A₀ W = p₀ i (W i) / p₀ i 0 := by
  intro W
  unfold A
  apply Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
  intro j _ ne
  have nz : j.val≠0 := fun h => ne (Fin.ext (h.trans fi.symm))
  rw [show W j=0 from VariableOrbitProjectTerminal.off nz _ _ _ _,div_self']

theorem base {m : ℕ} (hg : 3 ≤ g) (hm : 2 ≤ m) {y v : R} {x : k}
    (yv : y=((2*g+1:ℕ):R)^m*v) (point : x^(2*g+1)=(β*ι y)^2-d) :
    ∃ (b : k) (e : b^(2*g+1) = -d) (T : J), T^2=1 ∧
      A surj ker hξ ι hi hβ ne e (start g π (scale ξ g) m v) =
        pointIdealClass x (β*ι y) point / T := by
  let i : Fin g := ⟨0,by omega⟩
  let W := start g π (scale ξ g) m v
  obtain ⟨b,e,hx,hy⟩ := VariableOrbitProjectTwistOrigin.initial surj ker hξ ι hβ hg hm
    (i:=i) rfl yv point
  refine ⟨b,e,P surj ker hξ ι hi hβ ne e i 0,
    VariableOrbitProjectTwistPoint.two surj ker hξ ι hi hβ ne e i,?_⟩
  rw [at_first surj ker hξ ι hi hβ ne e i rfl m v]
  have yy : β * ι π^(g+1) * ι (W i) = β * ι y := by
    rw [←hy,map_mul,map_pow,mul_assoc]
  apply congrArg (· / P surj ker hξ ι hi hβ ne e i 0)
  change P surj ker hξ ι hi hβ ne e i (W i) = _
  change b + b*ι π*ι (X₀ i (W i)) = x at hx
  unfold P cl
  generalize_proofs
  simp only [hx,yy]

#print axioms at_first
#print axioms base

end
end Proofs.Beal.VariableOrbitProjectTwistStart
