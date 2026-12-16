module

public import Proofs.Beal.VariableOrbitRoomCubicMinor
public import Proofs.Beal.VariableOrbitRankAxis
import Mathlib.Tactic

/-! # Eight independent cubic readings for odd half order -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicRank
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Finset VariableOrbitRoomCubicLabels
open VariableOrbitRoomCubicRay (ev D)
open VariableOrbitRoomCubicFactor (gamma nonzero)
open VariableOrbitRayOrbitSum (phase)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {K : Type*} [Field K]
    [Algebra (ZMod q) K] {w : K}
local notation "Q" => ZMod q

theorem rank (hw : IsPrimitiveRoot w p) (big : 32<p) (large : 3<q) (ne : p ≠ q)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p) = p-1) :
    LinearIndependent Q (cubic (L w)) := by
  have cast (n : ℕ) (pos : 0<n) (lt : n<q) : (n:Q) ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt pos lt ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have two : (2:Q) ≠ 0 := by exact_mod_cast (cast 2 (by decide) (by omega))
  have six : (6:Q) ≠ 0 := by
    have three : (3:Q) ≠ 0 := by exact_mod_cast (cast 3 (by decide) large)
    rw [show (6:Q)=2*3 by ring]
    exact mul_ne_zero two three
  have two' : (2:K) ≠ 0 := by
    rw [← map_ofNat (algebraMap Q K) 2]
    exact (map_ne_zero_iff _ (algebraMap Q K).injective).mpr two
  have sq : 2*orderOf ((q:ZMod p)^2) = p-1 := by
    rw [Nat.Coprime.orderOf_pow (Nat.coprime_two_right.mpr degree),size]
  obtain ⟨inj,op⟩ := VariableOrbitRankAxis.separated big (fun i : Fin 16 => i.val+1)
    (by intro i; omega) (by intro i j; omega)
  have lin : LinearIndependent Q (fun j : Fin 16 => w^(j.val+1) - (w^(j.val+1))⁻¹) := by
    have val (j : Fin 16) : ((↑(j.val+1):ZMod p)).val = j.val+1 :=
      ZMod.val_natCast_of_lt (by omega)
    simpa only [phase,val] using VariableOrbitRankPhase.negative hw ne sq _ inj op
  have aux := VariableOrbitRoomCubicMinor.independent six lin
  have fac := mul_ne_zero (nonzero hw big two') (pow_ne_zero 16 (hw.ne_zero (by omega)))
  have li : LinearIndependent Q (fun i => (w^2-1)*(ev w D)^3 * cubic (L w) i) := by
    simpa only [VariableOrbitRoomCubicColumns.scaled hw big,Algebra.smul_def,map_intCast] using
      VariableOrbitRankCertified.scale _ aux fac
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c h
  apply Fintype.linearIndependent_iff.mp li c
  simp only [Algebra.smul_def] at h ⊢
  simp_rw [mul_left_comm _ ((w^2-1)*(ev w D)^3),←mul_sum,h,mul_zero]

theorem scaled (hw : IsPrimitiveRoot w p) (big : 32<p) (large : 3<q) (ne : p ≠ q)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p) = p-1)
    {c : K} (nc : c ≠ 0) :
    LinearIndependent Q (fun i => c * cubic (L w) i) :=
  VariableOrbitRankCertified.scale _ (rank hw big large ne degree size) nc

#print axioms rank
#print axioms scaled

end
end Proofs.Beal.VariableOrbitRoomCubicRank
