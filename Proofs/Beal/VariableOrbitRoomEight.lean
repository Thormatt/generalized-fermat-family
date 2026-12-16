module

public import Proofs.Beal.VariableOrbitRankAxis
import Mathlib.Tactic

/-! # Eight axis directions and a system of sixteen signed labels -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomEight
noncomputable section

open VariableOrbitRankAxis (value separated)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRankOrbit (tangent)
set_option maxHeartbeats 1200000

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {K : Type*} [Field K] [Algebra (ZMod q) K] {w : K}

def axis (p : ℕ) (j : Fin 8) : ZMod p := ((j.val+2:ℕ) : ZMod p)
def ray (p : ℕ) (j : Fin 16) : ZMod p := ((j.val+1:ℕ) : ZMod p)

theorem valid (big : 32<p) (j : Fin 8) : axis p j≠0 ∧ axis p j≠1 ∧ axis p j≠ -1 := by
  have h : (axis p j).val=j.val+2 := ZMod.val_natCast_of_lt (by omega)
  refine ⟨ZMod.val_pos.mp (by omega),fun e => ?_,fun e => ?_⟩
  · rw [e,ZMod.val_one] at h
    omega
  · have z : ((j.val+2+1:ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add,Nat.cast_one]
      change axis p j + 1 = 0
      rw [e,neg_add_cancel]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp z)

theorem ray_ne (big : 32<p) (j : Fin 16) : ray p j ≠ 0 := by
  have h : (ray p j).val=j.val+1 := ZMod.val_natCast_of_lt (by omega)
  exact ZMod.val_pos.mp (by omega)

theorem axis_independent (hw : IsPrimitiveRoot w p) (big : 32<p) (ne : p≠q)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
    {c : K} (nc : c≠0) :
    LinearIndependent (ZMod q) (fun i => c * value w (axis p i)) := by
  obtain ⟨inj,opp⟩ := separated big (fun i : Fin 8 => i.val+2)
    (by intro i; omega) (by intro i j h; exact Fin.ext (by omega))
  exact VariableOrbitRankAxis.any hw ne (by
    rw [Nat.Coprime.orderOf_pow (Nat.coprime_two_right.mpr degree),size]) (axis p) inj opp nc

theorem rays (hw : IsPrimitiveRoot w p) (big : 32<p) (ne : p≠q) (large : 2<q)
    {l : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) l)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1) :
    LinearIndependent (ZMod q) (fun i => tangent w (ray p i)) := by
  obtain ⟨inj,opp⟩ := separated big (fun i : Fin 16 => i.val+1)
    (by intro i; omega) (by intro i j h; exact Fin.ext (by omega))
  exact VariableOrbitRankBase.independent hw ne large (by
    rw [Nat.Coprime.orderOf_pow (Nat.coprime_two_right.mpr degree),size]) base (ray p) inj opp

#print axioms valid
#print axioms ray_ne
#print axioms axis_independent
#print axioms rays

end
end Proofs.Beal.VariableOrbitRoomEight
