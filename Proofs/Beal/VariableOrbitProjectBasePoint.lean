module

public import Proofs.Beal.VariableOrbitProjectCharacter
public import Proofs.Beal.VariableOrbitProjectStart
import Mathlib.Tactic

/-! # The initial interpolation class is the given point divided by a two-torsion class -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectBasePoint
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectScale (chart)
open VariableOrbitProjectDiskExist (abscissa equation residue)
open VariableOrbitProjectGeometric (on_curve simple curve)
open VariableOrbitProjectRelation (cl)
open VariableCover (Cover pointIdealClass powers PowerClasses)

variable {R K k : Type*} [CommRing R] [IsDomain R] [Field K] [Field k] [CharZero k]
    {g : ℕ} [hp : Fact (2*g+1).Prime] {ξ : R} {red : R →+* K}
    [IsAdicComplete (Ideal.span {1-ξ}) R]
    (surj : Function.Surjective red) (ker : ∀ a, red a=0 ↔ 1-ξ ∣ a)
    (hξ : IsPrimitiveRoot ξ (2*g+1)) (ι : R →+* k) (hi : Function.Injective ι)
    {b : k} (hb : 4*b^(2*g+1) = -1)
    [IsDedekindDomain (Cover (2*g+1) (1/4:k))]
local notation "J" => ClassGroup (Cover (2*g+1) (1/4:k))
local notation "π" => 1-ξ
local notation "X₀" => abscissa surj ker hξ
local notation "ch" => chart hξ ι hi hb
open VariableOrbitProjectLocalPoint (P A signed)
open VariableOrbitProjectSimple (scale)
local notation "p₀" => P surj ker hξ ι hi hb
local notation "A₀" => A surj ker hξ ι hi hb

open VariableOrbitProjectTerminal (start)
variable {m : ℕ} {v y x : R}

omit [IsDomain R] hp [IsDedekindDomain (Cover (2*g+1) (1/4:k))] in
theorem original (point : 4*x^(2*g+1)=y^2-1) : (ι x)^(2*g+1)=(ι y/2)^2-1/4 := by
  have e := congrArg ι point
  simp only [map_mul,map_pow,map_sub,map_one,map_ofNat] at e
  linear_combination e / 4

theorem supported (i : Fin g) (fi : i.val=0) (m : ℕ) (v : R) :
    let W := start g π (scale ξ g) m v
    A₀ W = p₀ i (W i) / p₀ i 0 := by
  intro W
  unfold A
  apply Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
  intro j _ ne
  have nz : j.val≠0 := fun h => ne (Fin.ext (h.trans fi.symm))
  rw [show W j=0 from VariableOrbitProjectTerminal.off nz _ _ _ _,div_self']

theorem eq_point (i : Fin g) {w : R} (point : 4*x^(2*g+1)=y^2-1)
    (ex : b + b * ι π * ι (X₀ i w)=ι x) (ey : π^(g+1)*w=y) :
    p₀ i w = pointIdealClass (ι x) (ι y/2) (original ι point) := by
  have yy : ι π^(g+1)/2*ι w=ι y/2 := by rw [←ey,map_mul,map_pow];ring
  unfold P cl
  generalize_proofs
  simp only [ex,yy]

theorem base (hg : 3≤g) (hm : 2≤m) (yv : y=((2*g+1:ℕ):R)^m*v)
    (point : 4*x^(2*g+1)=y^2-1) :
    ∃ (b : k) (e : 4*b^(2*g+1) = -1) (T : J), T^2=1 ∧
      A surj ker hξ ι hi e (start g π (scale ξ g) m v) =
        pointIdealClass (ι x) (ι y/2) (original ι point) / T := by
  let i : Fin g := ⟨0,by omega⟩
  obtain ⟨z,hz,hx,hy⟩ := VariableOrbitProjectStart.initial surj ker hξ hg hm
    (i:=i) rfl yv point
  have e : 4*(ι z)^(2*g+1) = -1 := by
    simpa only [map_mul,map_ofNat,map_pow,map_neg,map_one] using congrArg ι hz
  refine ⟨ι z,e,P surj ker hξ ι hi e i 0,VariableOrbitProjectLocalPoint.two surj ker hξ ι hi e i,?_⟩
  rw [supported surj ker hξ ι hi e i rfl m v,
    eq_point surj ker hξ ι hi e i point (by rw [←hx,map_add,map_mul,map_mul]) hy]

#print axioms original
#print axioms supported
#print axioms base

end
end Proofs.Beal.VariableOrbitProjectBasePoint
