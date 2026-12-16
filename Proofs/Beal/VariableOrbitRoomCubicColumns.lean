module

public import Proofs.Beal.VariableOrbitRoomCubicFactor
import Mathlib.Tactic

/-! # Expanding the cleared factors in sixteen phase differences -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicColumns
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitRoomCubicLabels VariableOrbitRoomCubicRay VariableOrbitRoomCubicFactor

/-- Columns number the pairs of degrees 16±j for j = 1,...,16. -/
def B : Fin 8 → Fin 16 → ℤ := ![
    ![-108,-203,-273,-312,-319,-298,-256,-204,-149,-100,-60,-32,-14,-5,-1,0],
    ![-163,-311,-429,-505,-532,-511,-449,-361,-263,-173,-100,-50,-20,-6,-1,0],
    ![-460,-860,-1154,-1316,-1343,-1253,-1077,-854,-623,-415,-249,-132,-60,-22,-6,-1],
    ![-495,-930,-1256,-1443,-1484,-1394,-1204,-957,-697,-462,-275,-144,-64,-23,-6,-1],
    ![-338,-633,-849,-968,-986,-919,-789,-626,-456,-303,-181,-96,-44,-17,-5,-1],
    ![-431,-810,-1094,-1257,-1292,-1212,-1046,-831,-605,-400,-237,-124,-56,-21,-6,-1],
    ![304,569,763,868,880,813,689,540,390,261,159,88,42,17,5,1],
    ![360,674,904,1028,1043,963,817,640,463,309,189,104,50,20,6,1]]

private def expand : (n : ℕ) → (Fin n → ℤ) → List ℤ
  | 0, _ => []
  | n+1, b =>
      plus (expand n fun i => b i.castSucc)
        (times (b (Fin.last n)) (plus (shift (16+(n+1)) [1]) (shift (16-(n+1)) [-1])))

private theorem ev_expand {R : Type*} [CommRing R] (x : R) (n : ℕ) (b : Fin n → ℤ) :
    ev x (expand n b) = ∑ j : Fin n, (b j:R) * (x^(16+(j.val+1)) - x^(16-(j.val+1))) := by
  induction n with
  | zero => simp [ev,expand]
  | succ n ih =>
    rw [expand,ev_plus,ih,ev_times,ev_plus,ev_shift,ev_shift,Fin.sum_univ_castSucc]
    simp [ev,sub_eq_add_neg]

private theorem verify (i : Fin 8) :
    plus (shift 2 (A i)) (times (-1) (A i)) = expand 16 (B i) := by
  fin_cases i <;> decide +kernel

variable {K : Type*} [Field K] {p : ℕ} {w : K}

theorem columns (ne : w ≠ 0) (i : Fin 8) :
    (w^2-1)*ev w (A i) = w^16 * ∑ j : Fin 16,
      (B i j:K) * (w^(j.val+1) - (w^(j.val+1))⁻¹) := by
  have eq (j : Fin 16) :
      w^(16+(j.val+1)) - w^(16-(j.val+1)) =
      w^16 * (w^(j.val+1) - (w^(j.val+1))⁻¹) := by
    rw [pow_add,mul_sub,← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ ne) |>.mpr
      (show w^(16-(j.val+1)) * w^(j.val+1) = w^16 by rw [←pow_add,Nat.sub_add_cancel (by omega)])]
  have h := congrArg (ev w) (verify i)
  simp only [ev_plus,ev_shift,ev_times,Int.cast_neg,Int.cast_one,neg_one_mul,ev_expand,eq] at h
  rw [sub_mul,one_mul,sub_eq_add_neg,h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem scaled (hw : IsPrimitiveRoot w p) (big : 32<p) (i : Fin 8) :
    (w^2-1)*(ev w D)^3 * cubic (L w) i = ev w gamma*w^16*∑ j : Fin 16,
      (B i j:K) * (w^(j.val+1) - (w^(j.val+1))⁻¹) := by
  rw [mul_assoc,←scale,show (fun j => ev w D * L w j) = (fun j => ev w (P j)) from
    funext (clear hw big),factor,mul_left_comm,columns (hw.ne_zero (by omega)),mul_assoc]

#print axioms columns
#print axioms scaled

end
end Proofs.Beal.VariableOrbitRoomCubicColumns
