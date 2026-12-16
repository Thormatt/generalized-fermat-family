module

public import Proofs.Beal.VariableOrbitRoomCubicRay
import Mathlib.Tactic

/-! # A common factor for all eight cleared cubics -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicFactor
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitRoomCubicLabels VariableOrbitRoomCubicRay

def conv : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: f, g => plus (times a g) (0 :: conv f g)

theorem ev_conv {R : Type*} [CommRing R] (x : R) (f g : List ℤ) :
    ev x (conv f g) = ev x f * ev x g := by
  induction f with
  | nil => simp [conv,ev]
  | cons a f ih => rw [conv,ev_plus,ev_times,ev,ev,ih,Int.cast_zero]; ring

/-- The extra terminal zeros align list lengths for the convolution check. -/
def gamma : List ℤ := [0,0,0,0,256,256,512,768,1280,1280,1792,1792,2048,1792,1792,1280,1280,768,512,256,256,0,0,0,0]

def A : Fin 8 → List ℤ := ![
    [0,-1,-5,-15,-37,-75,-137,-224,-341,-480,-639,-799,-951,-1072,-1154,-1180,-1154,-1072,-951,-799,-639,-480,-341,-224,-137,-75,-37,-15,-5,-1,0],
    [0,-1,-6,-21,-56,-121,-229,-384,-590,-833,-1101,-1365,-1606,-1794,-1917,-1957,-1917,-1794,-1606,-1365,-1101,-833,-590,-384,-229,-121,-56,-21,-6,-1,0],
    [-1,-6,-23,-66,-155,-315,-570,-938,-1424,-2015,-2677,-3358,-3993,-4512,-4853,-4972,-4853,-4512,-3993,-3358,-2677,-2015,-1424,-938,-570,-315,-155,-66,-23,-6,-1],
    [-1,-6,-24,-70,-168,-345,-630,-1042,-1587,-2246,-2981,-3730,-4424,-4986,-5354,-5481,-5354,-4986,-4424,-3730,-2981,-2246,-1587,-1042,-630,-345,-168,-70,-24,-6,-1],
    [-1,-5,-18,-49,-114,-230,-417,-686,-1043,-1475,-1962,-2461,-2930,-3310,-3563,-3648,-3563,-3310,-2930,-2461,-1962,-1475,-1043,-686,-417,-230,-114,-49,-18,-5,-1],
    [-1,-6,-22,-62,-146,-299,-546,-904,-1377,-1950,-2589,-3242,-3846,-4336,-4656,-4767,-4656,-4336,-3846,-3242,-2589,-1950,-1377,-904,-546,-299,-146,-62,-22,-6,-1],
    [1,5,18,47,106,206,367,596,907,1285,1720,2165,2588,2928,3157,3232,3157,2928,2588,2165,1720,1285,907,596,367,206,106,47,18,5,1],
    [1,6,21,56,125,245,434,708,1074,1525,2037,2568,3065,3472,3739,3832,3739,3472,3065,2568,2037,1525,1074,708,434,245,125,56,21,6,1]]

private theorem verify (i : Fin 8) :
    conv (P (row i).1)
      (plus (conv (P (row i).2.1) (P (row i).2.1))
        (times (-1) (conv (P (row i).2.2) (P (row i).2.2)))) =
      conv gamma (A i) := by
  fin_cases i <;> decide +kernel

theorem factor {R : Type*} [CommRing R] (x : R) (i : Fin 8) :
    cubic (fun j => ev x (P j)) i = ev x gamma * ev x (A i) := by
  have h := congrArg (ev x) (verify i)
  simpa only [cubic,pow_two,ev_conv,ev_plus,ev_times,Int.cast_neg,
    Int.cast_one,neg_one_mul,sub_eq_add_neg] using h

theorem gamma_eq {R : Type*} [CommRing R] (x : R) :
    ev x gamma = 2^8*x^4*(1+x^4)*(1-x+x^2)*(1+x+x^2+x^3+x^4)*
      (1+x+x^2+x^3+x^4+x^5+x^6) := by
  norm_num [gamma,ev]
  ring

theorem nonzero {K : Type*} [Field K] {p : ℕ} {w : K}
    (hw : IsPrimitiveRoot w p) (big : 32<p) (two : (2:K) ≠ 0) :
    ev w gamma ≠ 0 := by
  have clean {n : ℕ} (a b : K) (pos : 0<n) (le : n≤8) (id : w^n-1 = a*b) : a ≠ 0 := by
    have u := sub_ne_zero.mpr (away hw big pos le)
    rw [id] at u
    exact left_ne_zero_of_mul u
  rw [gamma_eq]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ (hw.ne_zero (by omega))))
    (clean (n:=8) _ (w^4-1) (by decide) (by decide) (by ring)))
    (clean (n:=6) _ ((w+1)*(w^3-1)) (by decide) (by decide) (by ring)))
    (clean (n:=5) _ (w-1) (by decide) (by decide) (by ring)))
    (clean (n:=7) _ (w-1) (by decide) (by decide) (by ring))

#print axioms factor
#print axioms nonzero

end
end Proofs.Beal.VariableOrbitRoomCubicFactor
