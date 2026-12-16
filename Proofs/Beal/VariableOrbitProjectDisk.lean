module

public import Proofs.Beal.VariableOrbitProjectSimple
public import Proofs.Beal.VariableOrbitProjectSource
import Mathlib.Tactic

/-! # Uniqueness and separation inside the lifted residue disks -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectDisk
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableOrbitProjectRoots
variable {R K k : Type*} [CommRing R] [Field K] [Field k] {g : ℕ}
    {ξ : R} {red : R →+* K}

theorem eval_congr (f : R[X]) {x y : R} (eq : red x = red y) :
    red (f.eval x) = red (f.eval y) := by
  rw [← eval_map_apply,← eval_map_apply,eq]

/-- Any two points of a residue disk with the same polynomial value
coincide, provided the derivative at the first point is a residue unit. -/
theorem unique [IsDomain R] {f : R[X]} {x y : R} (live : red (f.derivative.eval x) ≠ 0)
    (eq : red x = red y) (same : f.eval x = f.eval y) : x = y := by
  let P := f - C (f.eval x)
  have px : P.eval x = 0 := by simp [P]
  have py : P.eval y = 0 := by simp [P,same]
  have nz : red ((VariableOrbitProjectSource.slope P x).eval y) ≠ 0 := by
    rw [← eval_congr _ eq,VariableOrbitProjectSource.slope_eval px]
    simpa only [P,map_sub,derivative_C,sub_zero] using live
  have ny : (VariableOrbitProjectSource.slope P x).eval y ≠ 0 :=
    fun h => nz (by rw [h,map_zero])
  rw [VariableOrbitProjectSource.factor px,eval_mul,eval_sub,eval_X,eval_C] at py
  exact (sub_eq_zero.mp ((mul_eq_zero.mp py).resolve_right ny)).symm

variable [CharP K (2*g+1)]

theorem simple (one : red ξ = 1) {i : Fin g} {x : R}
    (hx : red x = red (root ξ i.val)) :
    red ((G ξ g * H ξ g).derivative.eval x) ≠ 0 := by
  rw [eval_congr _ hx]
  exact VariableOrbitProjectSimple.simple one i

theorem unique_at [IsDomain R] (one : red ξ = 1) {i : Fin g} {x y : R}
    (hx : red x = red (root ξ i.val)) (hy : red y = red (root ξ i.val))
    (same : (G ξ g * H ξ g).eval x = (G ξ g * H ξ g).eval y) : x = y :=
  unique (simple one hx) (hx.trans hy.symm) same

theorem disk {z : R[X]} {a : K} (hz : z.map red = C a) (x : R) :
    red (z.eval x) = a := by rw [← eval_map_apply,hz,eval_C]

variable {z w : R[X]} {i j : Fin g}

theorem distinct (one : red ξ = 1)
    (hz : z.map red = C (red (root ξ i.val))) (hw : w.map red = C (red (root ξ j.val)))
    (hij : i ≠ j) (x y : R) : z.eval x ≠ w.eval y := by
  intro h
  exact hij (VariableOrbitProjectSimple.inj one
    ((disk hz x).symm.trans ((congrArg red h).trans (disk hw y))))

theorem simple_map (ι : R →+* k) (hi : Function.Injective ι)
    (ne : ξ ≠ 1) (one : red ξ = 1) (hz : z.map red = C (red (root ξ i.val))) (x : R) :
    (C ((ι (1-ξ))⁻¹) * (G ξ g * H ξ g).map ι).derivative.eval (ι (z.eval x)) ≠ 0 := by
  rw [derivative_C_mul,derivative_map,eval_C_mul,eval_map_apply]
  have pi : ι (1-ξ) ≠ 0 := fun h => ne (sub_eq_zero.mp (hi (h.trans (map_zero ι).symm))).symm
  refine mul_ne_zero (inv_ne_zero pi) ?_
  have hh : red ((G ξ g * H ξ g).derivative.eval (z.eval x)) ≠ 0 :=
    simple one (i:=i) (disk hz x)
  exact fun h => hh (by rw [hi (h.trans (map_zero ι).symm),map_zero])

theorem distinct_map (ι : R →+* k) (hi : Function.Injective ι) (one : red ξ = 1)
    (hz : z.map red = C (red (root ξ i.val))) (hw : w.map red = C (red (root ξ j.val)))
    (hij : i ≠ j) (x y : R) : ι (z.eval x) ≠ ι (w.eval y) :=
  fun e => distinct one hz hw hij x y (hi e)

#print axioms eval_congr
#print axioms unique
#print axioms simple
#print axioms unique_at
#print axioms disk
#print axioms distinct
#print axioms simple_map
#print axioms distinct_map

end
end Proofs.Beal.VariableOrbitProjectDisk
