module

public import Proofs.Beal.VariableOrbitRankInfinityTest
import Mathlib.Tactic

/-! # Logarithmic derivatives of differences of cyclotomic labels -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityFactor
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 7400

open VariableAmbient VariableWitt
open VariableOrbitRayShiftDigit (D product root plain minus)
open VariableOrbitRayShiftDouble (d d_eq minus_unit)
open VariableOrbitRankProduct (δ factor)
open VariableOrbitRankInfinityWitt (units)

variable {q : ℕ} [hq : Fact q.Prime] {K : Type*} [Field K] [Finite K] [CharP K q]
local notation "π" => ρ q K
local notation "ι" => incl q K

/-- X is an unramified unit with logarithmic derivative a. -/
def At (X : T q K) (a : K) : Prop := ∃ x : W q K, ι x=X ∧ π x ≠ 0 ∧ D x=a

variable {X Y : T q K} {a b : K}

theorem At.ne (h : At X a) : X≠0 := by
  obtain ⟨x,rfl,u,_⟩ := h
  exact ((units x u).map ι).ne_zero

theorem At.mul (h : At X a) (k : At Y b) : At (X*Y) (a+b) := by
  obtain ⟨x,rfl,u,rfl⟩ := h
  obtain ⟨y,rfl,v,rfl⟩ := k
  exact ⟨x*y,map_mul ..,by rw [map_mul]; exact mul_ne_zero u v,product u v⟩

theorem At.inv (h : At X a) : At X⁻¹ (-a) := by
  obtain ⟨x,rfl,u,rfl⟩ := h
  obtain ⟨z,eq⟩ := isUnit_iff_exists_inv.mp (units x u)
  have z0 : π z≠0 := right_ne_zero_of_mul_eq_one (by rw [←map_mul,eq,map_one] : π x * π z=1)
  have e := product u z0
  have one : D (1:W q K) = 0 := plain (by rw [map_one,one_pow])
  rw [eq,one] at e
  exact ⟨z,eq_inv_of_mul_eq_one_right (by rw [←map_mul,eq,map_one]),z0,eq_neg_of_add_eq_zero_right e.symm⟩

theorem At.div (h : At X a) (k : At Y b) : At (X/Y) (a-b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact h.mul k.inv

theorem At.neg (h : At X a) (odd : Odd q) : At (-X) a := by
  have m : At (-1:T q K) 0 := ⟨-1,by rw [map_neg,map_one],
    by rw [map_neg,map_one];exact neg_ne_zero.mpr one_ne_zero,minus odd⟩
  simpa only [neg_one_mul,zero_add] using m.mul h

theorem At.flip (h : At (X-Y) a) (odd : Odd q) : At (Y-X) a := by
  rw [←neg_sub]
  exact h.neg odd

variable {p : ℕ} [hp : Fact p.Prime] {w : K} (hw : IsPrimitiveRoot w p)
include hw

theorem teich (n : ℕ) : At ((Z q w)^n) 0 := by
  refine ⟨liftRoot q (w^n),?_,?_,root q (w^n)⟩
  · rw [liftRoot_pow,map_pow];rfl
  · rw [residue_liftRoot]
    exact pow_ne_zero _ (hw.ne_zero hp.out.ne_zero)

theorem simple {n : ℕ} (pos : 0<n) (lt : n<p) :
    At (1-(Z q w)^n) (d q (w^n)) := by
  have cop := hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos lt)
  refine ⟨1-liftRoot q (w^n),?_,minus_unit (hw.pow_of_coprime n cop.symm),(d_eq _).symm⟩
  rw [map_sub,map_one,liftRoot_pow,map_pow];rfl

theorem edge {i j : ℕ} (lt : j < i) (small : i+j < p) :
    At (δ ((Z q w)^j)-δ ((Z q w)^i)) (d q (w^(i+j))+d q (w^(i-j))) := by
  have nz : Z q w≠0 := by simpa using (teich (q:=q) hw 1).ne
  have h := ((simple (q:=q) hw (by omega) small).mul
    (simple (q:=q) hw (n:=i-j) (by omega) (by omega))).div (teich hw i)
  rw [pow_add,pow_sub₀ _ nz lt.le,←div_eq_mul_inv,
    factor _ _ (pow_ne_zero i nz) (pow_ne_zero j nz),
    mul_div_cancel_left₀ _ (pow_ne_zero i nz),sub_zero] at h
  exact h

#print axioms At.div
#print axioms At.flip
#print axioms edge

end
end Proofs.Beal.VariableOrbitRankInfinityFactor
