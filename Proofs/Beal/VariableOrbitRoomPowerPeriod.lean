module

public import Proofs.Beal.VariableOrbitRoomPowerGap
public import Proofs.Beal.VariableOrbitCompositeProjection
import Mathlib.Tactic

/-! # A short Frobenius period collapses to one under the power restriction -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomPowerPeriod
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitCompositeProjection (pair)

def Avoid (k p q : ℕ) [Fact p.Prime] : Prop :=
  ∀ j : ℕ, 1≤j → j≤k → Nat.Coprime (orderOf (q:ZMod p)) (q^j-1)

variable {p q k : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (a : Preliminary p q)

include a

theorem of_good (h : VariableOrbitRoomPowerGap.good k p q) : Avoid k p q :=
  VariableOrbitRoomPowerGap.avoid a h

theorem exponent (u : (ZMod (p*q))ˣ) :
    u^((q-1)*orderOf (q:ZMod p)) = 1 := by
  obtain ⟨⟨v,w⟩,rfl⟩ := (pair a.h.ne.symm).surjective u
  have left : p-1 ∣ (q-1)*orderOf (q:ZMod p) := by
    rw [←a.size]
    obtain ⟨d,hd⟩ := a.odd
    have e : q-1 = 2*d := by omega
    rw [e]
    exact ⟨d,by ring⟩
  have lv : v^(p-1) = 1 := by rw [← ZMod.card_units]; exact pow_card_eq_one
  have rw' : w^(q-1) = 1 := by rw [← ZMod.card_units]; exact pow_card_eq_one
  rw [← map_pow, ← map_one (pair a.h.ne.symm)]
  apply congrArg
  ext1
  · change v^((q-1)*orderOf (q:ZMod p)) = 1
    exact orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_iff_pow_eq_one.mpr lv) left)
  · change w^((q-1)*orderOf (q:ZMod p)) = 1
    rw [pow_mul,rw',one_pow]

variable {K : Type*} [Field K] [CharP K q] (h : Avoid k p q)
include h

omit a [CharP K q] in
theorem short {y : K} (hy : y^((q-1)*orderOf (q:ZMod p)) = 1)
    {j : ℕ} (lo : 1 ≤ j) (hi : j ≤ k) (fixed : y^(q^j) = y) : y^q = y := by
  by_cases zy : y = 0
  · rw [zy,zero_pow hq.out.ne_zero]
  have jp : 1 ≤ q^j := pow_pos hq.out.pos _
  have ord : y^(q^j-1) = 1 := by
    apply mul_right_cancel₀ zy
    rw [←pow_succ,Nat.sub_add_cancel jp,fixed,one_mul]
  have z : (y^(q-1))^(q^j-1) = 1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,ord,one_pow]
  rw [pow_mul] at hy
  have one := Nat.eq_one_of_dvd_coprimes (h j lo hi)
    (orderOf_dvd_iff_pow_eq_one.mpr hy) (orderOf_dvd_iff_pow_eq_one.mpr z)
  have hy' : y^(q-1) = 1 := orderOf_eq_one_iff.mp one
  calc
    _ = y^(q-1) * y := by rw [←pow_succ,Nat.sub_add_cancel hq.out.pos]
    _ = _ := by rw [hy',one_mul]

omit a in
theorem collision {y : K} (hy : y^((q-1)*orderOf (q:ZMod p)) = 1)
    {i j : ℕ} (lt : i<j) (hi : j≤k) (eq : y^(q^i) = y^(q^j)) : y^q = y := by
  apply short h hy (j:=j-i) (by omega) (by omega)
  have f : Function.Injective (fun x : K => x^(q^i)) := (iterateFrobenius K q i).injective
  apply f
  dsimp
  rw [←pow_mul,←pow_add,Nat.sub_add_cancel lt.le,eq]

#print axioms of_good
#print axioms exponent
#print axioms short
#print axioms collision

end
end Proofs.Beal.VariableOrbitRoomPowerPeriod
