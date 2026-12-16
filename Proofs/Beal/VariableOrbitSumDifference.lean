module

public import Proofs.Beal.VariableOrbitFixedBlock
import Mathlib.Tactic

/-! # The twisted difference of a product before imposing the local test -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSumDifference
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitWordTransfer (word translated)

variable {G : Type*} [CommGroup G] (R : G →* G) {r : ℕ}

def twisted (r : ℕ) (w : List (ℕ × ℤ)) :=
  w.map fun u => (u.1, ((r:ℤ)^u.1) * u.2)

theorem iter_mul (x y : G) (i : ℕ) : R^[i] (x*y)=R^[i] x*R^[i] y := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply',ih,map_mul]

theorem iter_pow (x : G) (k : ℤ) (i : ℕ) : R^[i] (x^k)=(R^[i] x)^k := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply',ih,map_zpow]

theorem mul (x y : G) (w : List (ℕ × ℤ)) :
    word R (x*y) w=word R x w*word R y w := by
  induction w with
  | nil => simp [word]
  | cons u w ih =>
    obtain ⟨i,c⟩ := u
    simp only [word]
    rw [iter_mul,mul_zpow,ih,mul_mul_mul_comm]

theorem power (x : G) (k : ℤ) (w : List (ℕ × ℤ)) :
    word R (x^k) w=word R x w ^ k := by
  induction w with
  | nil => simp [word]
  | cons u w ih =>
    obtain ⟨i,c⟩ := u
    simp only [word]
    rw [iter_pow,ih,mul_zpow,←zpow_mul,mul_comm k,zpow_mul]

theorem apply (J : G →* G) (comm : Function.Commute J R) (x : G) (w : List (ℕ × ℤ)) :
    J (word R x w)=word R (J x) w := by
  induction w with
  | nil => simp [word]
  | cons u w ih =>
    obtain ⟨i,c⟩ := u
    simp only [word]
    rw [map_mul,map_zpow,comm.iterate_right i,ih]

variable (τ : G →* G) (conj : ∀ z, τ (R z)=R (τ^[r] z))
    {x d : G} (fixed : τ d=d)

include conj fixed in
theorem stays (w : List (ℕ × ℤ)) : τ (word R d w)=word R d w := by
  induction w with
  | nil => simp [word]
  | cons u w ih =>
    obtain ⟨i,c⟩ := u
    have a : τ (R^[i] d)=R^[i] d := by
      clear ih
      induction i with
      | zero => exact fixed
      | succ i hi => rw [Function.iterate_succ_apply',conj,Function.iterate_fixed hi]
    rw [word,map_mul,map_zpow,a,ih]

include conj fixed in
theorem relation {k : ℤ} (eq : τ x/x=d^k) (w : List (ℕ × ℤ)) :
    τ (word R x w) / word R x w = word R d (twisted r w)^k := by
  induction w with
  | nil => simp [word,twisted]
  | cons u w ih =>
    obtain ⟨i,c⟩ := u
    have e := (translated R τ conj (by rw [map_zpow,fixed] : τ (d^k)=d^k) eq i).2
    change _ = ((R^[i] d)^((r:ℤ)^i*c) * word R d (twisted r w))^k
    rw [word,map_mul,map_zpow,mul_div_mul_comm,←div_zpow,e,iter_pow,ih,mul_zpow]
    congr 1
    rw [←zpow_natCast,←zpow_mul,←zpow_mul,←zpow_mul]
    push_cast
    ring_nf

#print axioms stays
#print axioms relation

end
end Proofs.Beal.VariableOrbitSumDifference
