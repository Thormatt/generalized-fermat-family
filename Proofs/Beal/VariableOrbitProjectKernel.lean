module

public import Proofs.Beal.VariableSplitThirdChain
import Mathlib.Tactic

/-! # Rotation division is unique on a cyclic norm kernel at every depth -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectKernel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableSplitThirdChain (D)
variable {J : Type*} [CommGroup J] {q d : ℕ} {ρ φ : J →* J}

def norm (φ : J →* J) : ℕ → J →* J
  | 0 => 1
  | n+1 => MonoidHom.id J * (norm φ n).comp φ

@[simp] theorem zero (φ : J →* J) (x : J) : norm φ 0 x = 1 := rfl
theorem step (φ : J →* J) (n : ℕ) (x : J) :
    norm φ (n+1) x = x * norm φ n (φ x) := rfl

theorem fixed {x : J} (h : φ x = x) (n : ℕ) : norm φ n x = x^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [step,h,ih,pow_succ']

theorem telescope (φ : J →* J) (x : J) (n : ℕ) :
    norm φ n (x/φ x) = x/(φ^[n] x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [step,map_div,ih,Function.iterate_succ_apply]
    exact div_mul_div_cancel _ _ _

theorem commute (h : Function.Commute ρ φ) :
    Function.Commute (D ρ) φ := by
  intro x
  change φ x / ρ (φ x) = φ (x / ρ x)
  rw [map_div, h x]

theorem compatible {A : J →* J} (h : Function.Commute A φ) (n : ℕ) :
    Function.Commute A (norm φ n) := by
  intro x
  induction n generalizing x with
  | zero => rw [zero,map_one,zero]
  | succ n ih => rw [step,step,map_mul,ih,h x]

theorem coprime {x : J} (cop : q.Coprime d) (kill : x^q = 1) (zero : x^d = 1) :
    x=1 := by
  have o := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one kill) (orderOf_dvd_of_pow_eq_one zero)
  rw [cop.gcd_eq_one,Nat.dvd_one] at o
  exact orderOf_eq_one_iff.mp o

structure Cyclic (q d : ℕ) (ρ φ : J →* J) : Prop where
  cop : q.Coprime d
  period : ∀ x : J, φ^[d] x = x
  comm : Function.Commute ρ φ
  kernel : ∀ x : J, ρ x=x → x^q=1 ∧ φ x=x

namespace Cyclic
variable (c : Cyclic q d ρ φ)
include c

theorem project (x : J) : norm φ d (x/φ x) = 1 := by rw [telescope,c.period,div_self']

theorem simple {x : J} (nx : norm φ d x=1) (dx : D ρ x=1) : x=1 := by
  obtain ⟨kill,h⟩ := c.kernel x (div_eq_one.mp dx).symm
  rw [fixed h] at nx
  exact coprime c.cop kill nx

theorem injective {x y : J} (nx : norm φ d x=1) (ny : norm φ d y=1)
    (eq : D ρ x = D ρ y) : x=y := by
  rw [← div_eq_one]
  exact c.simple (by rw [map_div,nx,ny,div_self']) (by rw [map_div,eq,div_self'])

theorem powers (n : ℕ) {x y : J} (nx : norm φ d x=1) (ny : norm φ d y=1)
    (eq : (D ρ)^[n] x = (D ρ)^[n] y) : x=y := by
  induction n with
  | zero => exact eq
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at eq
    apply ih
    have cm := (compatible (commute c.comm) d).symm.iterate_right n
    apply c.injective _ _ eq
    · rw [cm x,nx]
      exact Function.iterate_fixed (map_one (D ρ)) n
    rw [cm y,ny]
    exact Function.iterate_fixed (map_one (D ρ)) n

end Cyclic

#print axioms Cyclic.project
#print axioms Cyclic.powers

end
end Proofs.Beal.VariableOrbitProjectKernel
