module

public import Proofs.Beal.VariableOrbitRankInfinityDepth
public import Proofs.Beal.VariableOrbitShiftDepth
import Mathlib.Tactic

/-! # A common lift of a field element and its reduction through rational operations -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityReduction
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankProduct (δ Y Z r)
open VariableOrbitRankCross (cross)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)
open VariableOrbitRankInfinityLinear (step)
open VariableOrbitRankInfinityDepth (leading displacement shift)
variable {R K L : Type*} [CommRing R] [Field K] [Field L]
  {π : R →+* K} {ι : R →+* L}
  {a b c d : L} {u v y z : K} {q m g : ℕ}
set_option maxHeartbeats 1900000

def Red (π : R →+* K) (ι : R →+* L) (a : L) (u : K) : Prop :=
  ∃ x, ι x=a ∧ π x=u

def UnitsLift (π : R →+* K) : Prop := ∀ b, π b≠0 → IsUnit b

theorem units [IsAdicComplete (Ideal.span {(q:R)}) R]
    (surj : Function.Surjective π) (ker : ∀ r, π r=0 ↔ (q:R)∣r) : UnitsLift π :=
  fun _ h => VariableCusp.unit_of_residue surj ker h

namespace Red

theorem of (x : R) : Red π ι (ι x) (π x) := ⟨x,rfl,rfl⟩

theorem one : Red π ι 1 1 := ⟨1,map_one _,map_one _⟩

theorem intCast (n : ℤ) : Red π ι (n:L) (n:K) := ⟨n,map_intCast _ _,map_intCast _ _⟩

theorem natCast (n : ℕ) : Red π ι (n:L) (n:K) := ⟨n,map_natCast _ _,map_natCast _ _⟩

theorem two : Red π ι 2 2 := ⟨2,map_ofNat _ _,map_ofNat _ _⟩

theorem add (h : Red π ι a u) (k : Red π ι b v) : Red π ι (a+b) (u+v) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := k
  exact ⟨x+y,map_add ..,map_add ..⟩

theorem sub (h : Red π ι a u) (k : Red π ι b v) : Red π ι (a-b) (u-v) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := k
  exact ⟨x-y,map_sub ..,map_sub ..⟩

theorem neg (h : Red π ι a u) : Red π ι (-a) (-u) := by
  obtain ⟨x,rfl,rfl⟩ := h
  exact ⟨-x,map_neg ..,map_neg ..⟩

theorem mul (h : Red π ι a u) (k : Red π ι b v) : Red π ι (a*b) (u*v) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := k
  exact ⟨x*y,map_mul ..,map_mul ..⟩

theorem pow (h : Red π ι a u) (n : ℕ) : Red π ι (a^n) (u^n) := by
  obtain ⟨x,rfl,rfl⟩ := h
  exact ⟨x^n,map_pow ..,map_pow ..⟩

theorem nz (h : Red π ι a u) (ok : UnitsLift π) (n : u≠0) : a≠0 := by
  obtain ⟨x,rfl,rfl⟩ := h
  exact ((ok x n).map ι).ne_zero

theorem inv (h : Red π ι a u) (ok : UnitsLift π) (n : u≠0) :
    Red π ι a⁻¹ u⁻¹ := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨b,e⟩ := isUnit_iff_exists_inv.mp (ok x n)
  exact ⟨b,eq_inv_of_mul_eq_one_right (by rw [←map_mul,e,map_one]),
    eq_inv_of_mul_eq_one_right (by rw [←map_mul,e,map_one])⟩

theorem div (h : Red π ι a u) (k : Red π ι b v) (ok : UnitsLift π) (n : v≠0) :
    Red π ι (a/b) (u/v) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (k.inv ok n)

theorem ray (h : Red π ι a u) (ok : UnitsLift π) (n : u≠1) :
    Red π ι (r a) (r u) :=
  (one.add h).div (one.sub h) ok (sub_ne_zero.mpr n.symm)

theorem delta (h : Red π ι a u) (ok : UnitsLift π) (n : u≠0) :
    Red π ι (δ a) (δ u) :=
  (one.sub h).mul (one.sub (h.inv ok n))

theorem cr (h : Red π ι a u) (j : Red π ι b v) (k : Red π ι c y)
    (l : Red π ι d z) (ok : UnitsLift π) (jk : v≠y) (la : z≠u) :
    Red π ι (cross a b c d) (cross u v y z) :=
  ((l.sub k).mul (j.sub h)).div ((j.sub k).mul (l.sub h)) ok
    (mul_ne_zero (sub_ne_zero.mpr jk) (sub_ne_zero.mpr la))

#print axioms cr
#print axioms ray
end Red

end
end Proofs.Beal.VariableOrbitRankInfinityReduction
