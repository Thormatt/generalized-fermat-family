module

public import Proofs.Beal.VariableOrbitRoomCubicLabels
import Mathlib.Tactic

/-! # Clearing the seven ray denominators -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicRay
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitRayWildAxis (ray)
open VariableOrbitRoomCubicLabels

/- Finite lists store integer polynomials in increasing degree.
The small identities below are certified on coefficients before
evaluation, so they remain usable over arbitrary fields. -/
def ev {R : Type*} [CommRing R] (x : R) : List ℤ → R
  | [] => 0
  | a :: l => (a : R) + x * ev x l

def plus : List ℤ → List ℤ → List ℤ
  | [], f => f
  | f, [] => f
  | a :: f, b :: g => (a+b) :: plus f g

def times (a : ℤ) (f : List ℤ) := f.map (a * ·)

def shift (n : ℕ) (f : List ℤ) := List.replicate n (0:ℤ) ++ f

section
variable {R : Type*} [CommRing R] (x : R)

theorem ev_plus (f g : List ℤ) : ev x (plus f g) = ev x f + ev x g := by
  induction f generalizing g with
  | nil => simp [plus,ev]
  | cons a f ih =>
    cases g with
    | nil => simp [plus,ev]
    | cons b g => rw [plus,ev,ih,ev,ev,Int.cast_add]; ring

theorem ev_times (a : ℤ) (f : List ℤ) : ev x (times a f) = (a:R) * ev x f := by
  unfold times
  induction f with
  | nil => simp [ev]
  | cons b f ih => rw [List.map_cons,ev,ih,ev,Int.cast_mul]; ring

theorem ev_shift (n : ℕ) (f : List ℤ) : ev x (shift n f) = x^n * ev x f := by
  unfold shift
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.cons_append,ev,ih,Int.cast_zero]; ring

end

def D : List ℤ := [-1,-2,-4,-6,-8,-9,-9,-7,-4,0,4,7,9,9,8,6,4,2,1]

def P : Fin 4 → List ℤ := ![
    [0,-4,-16,-32,-56,-80,-108,-132,-148,-152,-148,-132,-108,-80,-56,-32,-16,-4,0],
    [0,-4,-8,-24,-32,-56,-68,-92,-92,-104,-92,-92,-68,-56,-32,-24,-8,-4,0],
    [0,-4,-8,-16,-32,-48,-60,-76,-84,-88,-84,-76,-60,-48,-32,-16,-8,-4,0],
    [0,4,8,16,24,40,52,68,76,80,76,68,52,40,24,16,8,4,0]]

private def num : Fin 7 → List ℤ := ![
    [-1,-4,-10,-20,-34,-51,-69,-85,-96,-100,-96,-85,-69,-51,-34,-20,-10,-4,-1],
    [-1,-2,-6,-10,-18,-25,-35,-41,-48,-48,-48,-41,-35,-25,-18,-10,-6,-2,-1],
    [-1,-2,-4,-8,-12,-17,-23,-27,-30,-32,-30,-27,-23,-17,-12,-8,-4,-2,-1],
    [-1,-2,-4,-6,-10,-13,-17,-19,-22,-22,-22,-19,-17,-13,-10,-6,-4,-2,-1],
    [-1,-2,-4,-6,-8,-11,-13,-15,-16,-16,-16,-15,-13,-11,-8,-6,-4,-2,-1],
    [-1,-2,-4,-6,-8,-9,-11,-11,-12,-12,-12,-11,-11,-9,-8,-6,-4,-2,-1],
    [-1,-2,-4,-6,-8,-9,-9,-9,-8,-8,-8,-9,-9,-9,-8,-6,-4,-2,-1]]

private theorem cancel (j : Fin 7) :
    plus D (shift (j.val+1) D) =
    plus (num j) (times (-1) (shift (j.val+1) (num j))) := by
  fin_cases j <;> decide +kernel

private def formula : Fin 4 → List ℤ :=
  ![(plus (times (2) (num 0))
       (plus (times (2) (num 1))
       (plus (times (-2) (num 2))
       (plus (times (-4) (num 3))
       (plus (times (-2) (num 4))
       (plus (times (2) (num 5))
       (times (2) (num 6)))))))),
    (plus (times (2) (num 0))
       (plus (times (-2) (num 1))
       (plus (times (2) (num 2))
       (plus (times (-4) (num 3))
       (plus (times (2) (num 4))
       (plus (times (-2) (num 5))
       (times (2) (num 6)))))))),
    (plus (times (2) (num 0))
       (plus (times (-2) (num 1))
       (plus (times (-2) (num 2))
       (plus (times (4) (num 3))
       (plus (times (-2) (num 4))
       (plus (times (-2) (num 5))
       (times (2) (num 6)))))))),
    (plus (times (-2) (num 0))
       (plus (times (2) (num 1))
       (plus (times (2) (num 2))
       (plus (times (-2) (num 4))
       (plus (times (-2) (num 5))
       (times (2) (num 6)))))))]

private theorem verify (i : Fin 4) : P i = formula i := by
  fin_cases i <;> decide +kernel

variable {K : Type*} [Field K] {p : ℕ} {w : K}

theorem away (hw : IsPrimitiveRoot w p) (big : 32<p) {n : ℕ} (pos : 0<n) (le : n≤8) :
    w^n ≠ 1 := by
  intro h
  exact (show n<p by omega).not_ge (Nat.le_of_dvd pos (hw.dvd_of_pow_eq_one _ h))

private theorem ray_eq (hw : IsPrimitiveRoot w p) (big : 32<p) (j : Fin 7) :
    ev w D * ray (w^(j.val+1)) = ev w (num j) := by
  have e := congrArg (ev w) (cancel j)
  simp only [ev_plus,ev_shift,ev_times,Int.cast_neg,Int.cast_one] at e
  rw [ray,←mul_div_assoc,div_eq_iff (sub_ne_zero.mpr (away hw big (by omega) (by omega)).symm)]
  linear_combination e

theorem clear (hw : IsPrimitiveRoot w p) (big : 32<p) (i : Fin 4) :
    ev w D * L w i = ev w (P i) := by
  rw [verify]
  have e0 : ev w D * ray (w^1) = ev w (num 0) := ray_eq hw big 0
  have e1 : ev w D * ray (w^2) = ev w (num 1) := ray_eq hw big 1
  have e2 : ev w D * ray (w^3) = ev w (num 2) := ray_eq hw big 2
  have e3 : ev w D * ray (w^4) = ev w (num 3) := ray_eq hw big 3
  have e4 : ev w D * ray (w^5) = ev w (num 4) := ray_eq hw big 4
  have e5 : ev w D * ray (w^6) = ev w (num 5) := ray_eq hw big 5
  have e6 : ev w D * ray (w^7) = ev w (num 6) := ray_eq hw big 6
  rw [pow_one] at e0
  fin_cases i <;> simp [L,formula,ev_plus,ev_times,←e0,←e1,←e2,←e3,←e4,←e5,←e6] <;> ring

#print axioms clear

end
end Proofs.Beal.VariableOrbitRoomCubicRay
