module

public import Proofs.Beal.VariableOrbitCMLineSigns
public import Proofs.Beal.VariableOrbitCompositeProjection
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-! # The p-component of a null character for gcd equal to two -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMLineQuadratic
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open VariableAwayFields (Range exponent)
open VariableOrbitCompositeProjection (pair spec)
open VariableOrbitCMKernel (kernel)
open VariableOrbitCMLine (zero)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)
local notation "U" => (ZMod (p*q))ˣ
local notation "P" => (ZMod p)ˣ

def lift : P →* U where
  toFun u := pair h.ne.symm (u,1)
  map_one' := map_one (pair h.ne.symm)
  map_mul' u v := by
    rw [← map_mul]
    simp

theorem lift_exponent : lift h (-1) = exponent h := rfl

theorem recover (v : U) (hv : ZMod.unitsMap (dvd_mul_left q p) v = 1) :
    lift h (ZMod.unitsMap (dvd_mul_right p q) v) = v := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (pair h.ne.symm).surjective v
  have hx : ZMod.unitsMap (dvd_mul_right p q) (pair h.ne.symm (a,b)) = a := by
    apply Units.ext
    rw [ZMod.unitsMap_val,ZMod.cast_eq_val,(spec h.ne.symm a b).1]
  have hy : b = 1 := by
    apply Units.ext
    have he := congrArg Units.val hv
    rwa [ZMod.unitsMap_val,ZMod.cast_eq_val,(spec h.ne.symm a b).2] at he
  rw [hx,hy]
  rfl

variable (gcd : Nat.gcd (p-1) (q-1) = 2) (χ : (ZMod (p*q))ˣ →* (ZMod q)ˣ)
include gcd

theorem sq (u : P) : (χ (lift h u))^2 = 1 := by
  have l : u^(p-1) = 1 := by
    rw [← ZMod.card_units]
    exact pow_card_eq_one
  have r : (χ (lift h u))^(q-1) = 1 := by
    rw [← ZMod.card_units]
    exact pow_card_eq_one
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [← gcd]
  refine Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr ?_) (orderOf_dvd_iff_pow_eq_one.mpr r)
  rw [← map_pow, ← map_pow,l,map_one,map_one]

include h in
theorem quadratic (v : U) (hv : ZMod.unitsMap (dvd_mul_left q p) v = 1) :
    χ v = 1 ∨ χ v = -1 := by
  have pow : (χ v:ZMod q)^2 = 1 := by
    have eq := sq h gcd χ (ZMod.unitsMap (dvd_mul_right p q) v)
    rw [recover h v hv] at eq
    rw [← Units.val_pow_eq_pow_val,eq,Units.val_one]
  exact (sq_eq_one_iff.mp pow).imp Units.ext Units.ext

theorem of_square (u : P) (hu : IsSquare (u : ZMod p)) : χ (lift h u) = 1 := by
  obtain ⟨v,hv⟩ := hu
  have vn : v ≠ 0 := by
    intro e
    apply u.ne_zero
    rw [hv,e,zero_mul]
  have eq : u = (Units.mk0 v vn)^2 := by
    apply Units.ext
    rw [pow_two,Units.val_mul]
    exact hv
  rw [eq,map_pow,map_pow,sq h gcd]

theorem nonsquare (anti : χ (exponent h) = -1) : ¬ IsSquare (-1 : ZMod p) := by
  have dvd : 2 ∣ q-1 := gcd ▸ Nat.gcd_dvd_right (p-1) (q-1)
  let _ : Fact (2 < q) := ⟨by have := hq.out.two_le; omega⟩
  intro hs
  have bad := of_square h gcd χ (-1) hs
  rw [lift_exponent,anti] at bad
  exact ZMod.neg_one_ne_one (congrArg Units.val bad)

theorem three (anti : χ (exponent h) = -1) : p%4 = 3 := by
  by_contra ne
  exact nonsquare h gcd χ anti (ZMod.exists_sq_eq_neg_one_iff.mpr ne)

theorem legendre (anti : χ (exponent h) = -1)
    (v : U) (hv : ZMod.unitsMap (dvd_mul_left q p) v = 1) :
    (χ v:ZMod q) = (legendreSym p ((v:ZMod (p*q)).val:ℤ) : ZMod q) := by
  let u := ZMod.unitsMap (dvd_mul_right p q) v
  let a : ℤ := (v:ZMod (p*q)).val
  have au : (a:ZMod p) = (u:ZMod p) := by
    rw [show (u:ZMod p) = _ from ZMod.unitsMap_val _ v,ZMod.cast_eq_val]
    simp [a]
  have nz : (a:ZMod p) ≠ 0 := au ▸ u.ne_zero
  change (χ v:ZMod q) = (legendreSym p a:ZMod q)
  rw [← show lift h u = v from recover h v hv]
  rcases legendreSym.eq_one_or_neg_one p nz with eq|eq
  · have hu := (legendreSym.eq_one_iff p nz).mp eq
    rw [au] at hu
    rw [of_square h gcd χ u hu,Units.val_one,eq,Int.cast_one]
  · have neg : legendreSym p (-1) = -1 := by
      apply (legendreSym.eq_neg_one_iff p).mpr
      rw [Int.cast_neg,Int.cast_one]
      exact nonsquare h gcd χ anti
    have notzero : (((-1:ℤ)*a:ℤ) : ZMod p) ≠ 0 := by
      simp [nz]
    have minus : IsSquare (((-1:P) * u : P) : ZMod p) := by
      have he : legendreSym p ((-1)*a) = 1 := by rw [legendreSym.mul,neg,eq]; norm_num
      have hsq := (legendreSym.eq_one_iff p notzero).mp he
      simpa only [Int.cast_mul,Int.cast_neg,Int.cast_one,au,Units.val_mul,Units.val_neg,
        Units.val_one] using hsq
    have eq' := of_square h gcd χ _ minus
    rw [map_mul,lift_exponent,map_mul,anti,neg_one_mul] at eq'
    rw [neg_eq_iff_eq_neg.mp eq',Units.val_neg,Units.val_one,eq,Int.cast_neg,Int.cast_one]

theorem forced (oq : Odd q) (hz : zero (kernel h) χ) :
    p%4 = 3 ∧ ∀ v : U, ZMod.unitsMap (dvd_mul_left q p) v = 1 →
      (χ v:ZMod q) = (legendreSym p ((v:ZMod (p*q)).val:ℤ) : ZMod q) := by
  have anti := (VariableOrbitCMLineSigns.signs h oq χ hz).2.2
  exact ⟨three h gcd χ anti,legendre h gcd χ anti⟩

#print axioms quadratic
#print axioms three
#print axioms legendre
#print axioms forced

end
end Proofs.Beal.VariableOrbitCMLineQuadratic
