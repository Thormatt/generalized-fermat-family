module

public import Proofs.Beal.VariableOrbitRayAxisLaurent
import Mathlib.Tactic

/-! # The orbit-weight table transforms to the trace of the axis tangent -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAxisOrbit
open Finset
open VariableOrbitRayOrbitSum (phase mul)
open VariableOrbitRayAxisLaurent (short weight transform)
open VariableOrbitRayWildAxis (delta ray map_delta map_ray)
noncomputable section
set_option maxHeartbeats 950000

variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] {w : K}

def vector (r d : ℕ) (a i : ZMod p) : ℤ :=
  ∑ h ∈ range d, weight r (i / a^h)

def target (q : ℕ) (w : K) := delta w^(q-1)*ray w

def traced (q : ℕ) [Fact q.Prime] [Finite K] [Algebra (ZMod q) K]
    (w : K) (i : ZMod p) : ZMod q :=
  Algebra.trace (ZMod q) K (target q (phase w i))

variable [Algebra (ZMod q) K]

theorem away (hw : IsPrimitiveRoot w p) : (q:ZMod p) ≠ 0 := by
  have n := hw.neZero'
  rw [Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_prime hq.out]
  refine not_or.mpr ⟨hp.out.ne_one,fun e => ?_⟩
  have : CharP K q := charP_of_injective_ringHom (algebraMap (ZMod q) K).injective q
  exact n.out (by rw [e,CharP.cast_eq_zero K q])

theorem move (hw : IsPrimitiveRoot w p) (hr : short q r p) (u : ZMod p) (h : ℕ) :
    ∑ i : ZMod p, (weight r (i/(q:ZMod p)^h):K)*phase w (u*i) =
      -(p:K)*target q ((phase w u)^(q^h)) := by
  have n := pow_ne_zero h (away (q:=q) hw)
  rw [← Equiv.sum_comp (Equiv.mulRight₀ ((q:ZMod p)^h) n)]
  have e : phase w (u*(q:ZMod p)^h) = (phase w u)^(q^h) := by
    rw [mul hw.pow_eq_one,phase,←Nat.cast_pow,ZMod.val_natCast]
    exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (by rw [phase,pow_right_comm,
      hw.pow_eq_one,one_pow])
  rw [←e,target,←transform hw hr]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.mulRight₀_apply,mul_div_cancel_right₀ _ n]
  rw [mul_comm i,mul_assoc]

variable [Finite K]

theorem trace (hw : IsPrimitiveRoot w p) (hr : short q r p) (u : ZMod p) :
    ∑ i : ZMod p, (vector r (Module.finrank (ZMod q) K) (q:ZMod p) i:K) * phase w (u*i) =
      -(p:K)*algebraMap (ZMod q) K (traced q w u) := by
  have : CharP K q := charP_of_injective_ringHom (algebraMap (ZMod q) K).injective q
  simp only [vector,Int.cast_sum,sum_mul,traced,FiniteField.algebraMap_trace_eq_sum_pow,
    Nat.card_zmod]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [move hw hr,←iterateFrobenius_def,←iterateFrobenius_def,target,target,map_mul,
    map_pow,map_delta,map_ray]

#print axioms move
#print axioms trace
end
end Proofs.Beal.VariableOrbitRayAxisOrbit
