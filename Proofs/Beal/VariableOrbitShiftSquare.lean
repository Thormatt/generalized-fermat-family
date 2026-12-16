module

public import Proofs.Beal.VariableOrbitShiftSupport
import Mathlib.Tactic

/-! # Squaring a hypothetical three-shift profile

At each Frobenius frequency the transformed profile contributes a
nonzero multiple of delta to the q-th power. Cancelling this factor
leaves the same cubic identity on the entire orbit and its inverse.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftSquare
open VariableOrbitRayOrbitSum (phase primitive)
open VariableOrbitRayWildAxis (delta ray delta_unit ratio map_delta)
open VariableOrbitRayAxisOrbit (target)
open VariableOrbitShiftTangent (opposite)
open VariableOrbitShiftTransform (freq)
open VariableOrbitShiftSupport (at_orbit empty)
noncomputable section
set_option maxHeartbeats 1000000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod q) K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "D" => Module.finrank Q K

omit hq [Finite K] [Algebra (ZMod q) K] in
theorem nz (large : 2<p) (hw : IsPrimitiveRoot w p) : target q w ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (delta_unit hw hp.out.one_lt))
    (div_ne_zero ?_ (sub_ne_zero.mpr (hw.ne_one hp.out.one_lt).symm))
  intro h
  have e : w= -1 := eq_neg_of_add_eq_zero_right h
  have d := hw.dvd_of_pow_eq_one 2 (by rw [e,neg_one_sq])
  exact large.not_ge (Nat.le_of_dvd (by decide) d)

omit [Finite K] in
theorem cancel (hw : IsPrimitiveRoot w p) {C : K}
    (eq : C * delta (w^q) = (p:K) * target q w) :
    C^2 * delta w^4 = (p:K)^2 * (delta w^2 - 4*delta w) := by
  have : CharP K q := charP_of_injective_ringHom (algebraMap Q K).injective q
  have pow : delta (w^q) = delta w^q := (map_delta (frobenius K q) w).symm
  have step : C * delta w = (p:K) * ray w := by
    apply mul_right_cancel₀ (pow_ne_zero (q-1) (delta_unit hw hp.out.one_lt))
    rw [pow,target,← Nat.sub_add_cancel hq.out.one_le,pow_succ,
      Nat.add_sub_cancel] at eq
    linear_combination eq
  calc
    _ = (C*delta w)^2 * delta w^2 := by ring
    _ = _ := by
      rw [step,mul_pow]
      linear_combination (p:K)^2 * delta w * ratio hw hp.out.one_lt

theorem global (hw : IsPrimitiveRoot w p) (large : 2<p)
    (ord : orderOf (q:P) = D) (odd : Odd D) {C : K}
    (form : ∀ u : P, freq q w u = C * delta (phase w u ^ q)) :
    C ≠ 0 ∧ ∀ u : P, C^2 * delta (phase w u)^4 =
      (p:K)^2 * (delta (phase w u)^2 - 4*delta (phase w u)) := by
  have : CharP K q := charP_of_injective_ringHom (algebraMap Q K).injective q
  have nzp := hw.neZero'.out
  have nzq := VariableOrbitRayAxisOrbit.away (q:=q) hw
  have ne : C ≠ 0 := by
    have st := (form ((q:P)^0)).symm.trans (at_orbit hw large ord odd odd.pos)
    intro n
    rw [n,zero_mul] at st
    exact mul_ne_zero nzp (nz large (primitive hw (pow_ne_zero _ nzq))) st.symm
  refine ⟨ne,fun u => ?_⟩
  by_cases u0 : u=0
  · simp [u0,phase,delta]
    ring
  have e : freq q w u ≠ 0 := by
    rw [form,← show frobenius K q (phase w u) = phase w u ^ q from rfl]
    exact mul_ne_zero ne (delta_unit ((primitive hw u0).map_of_injective
      (frobenius K q).injective) hp.out.one_lt)
  have hit : ∃ j < D, (q:P)^j = u ∨ -((q:P)^j) = u := by
    by_contra! h
    exact e (empty hw h)
  obtain ⟨j,hj,h⟩ := hit
  have st := cancel (primitive hw (pow_ne_zero j nzq))
    ((form _).symm.trans (at_orbit hw large ord odd hj))
  rcases h with h|h
  · rw [←h]; exact st
  rw [←h,opposite hw]
  simpa only [delta,inv_inv,add_comm] using st

#print axioms cancel
#print axioms global

end
end Proofs.Beal.VariableOrbitShiftSquare
