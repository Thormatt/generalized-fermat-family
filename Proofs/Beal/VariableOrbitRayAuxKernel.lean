module

public import Proofs.Beal.VariableOrbitRayAuxPolynomial
public import Proofs.Beal.VariableOrbitRayUnitFoldTest
import Mathlib.Tactic

/-! # Two common rows detect global unit powers -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxKernel
open Finset NumberField VariableUnits VariableRealFactor
open VariableOrbitRayUnitEquation (index Common)
noncomputable section
set_option maxHeartbeats 800000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p

open VariableOrbitRayUnitDual (Dual)
open VariableOrbitRayUnitFold (vector)
open VariableFoldedMatrix (DigitData equations)
variable {v w L : ZMod p → ZMod q} {c : ZMod q} {e : Word p q}

theorem combine (first : Common v e) (second : Common w e) :
    Common (v + w) e := by
  obtain ⟨x,hx⟩ := first
  obtain ⟨y,hy⟩ := second
  refine ⟨x+y,fun a ha => ?_⟩
  rw [←hx a ha,←hy a ha,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

theorem recover (dual : Dual (v + w) L c) (first : Common v e)
    (second : Common w e) : e = 0 :=
  VariableOrbitRayUnitDual.recover dual (combine first second)

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
    (ne : q ≠ p) (hl : 2 < q) (d : DigitData p q)

include hz ne hl

theorem congruence (e : Word p q) (y : O K) (r : ℤ) (hr : ¬ (q : ℤ) ∣ r)
    (hd : (q:O K)^2 ∣ (unitWord hz e:O K)*y^q - (r:O K)) : Common (vector d) e := by
  apply VariableOrbitRayUnitFoldTest.constant ne (hq.out.odd_of_ne_two hl.ne')
  apply equations hz ne hl d _ (circular_embed hz) e (embed K y) r hr
  have lo := map_dvd (embed K) hd
  simp only [unitWord,Units.coe_prod,Units.val_pow_eq_pow_val,
    map_sub,map_natCast,map_intCast,map_prod,map_mul,map_pow] at lo
  exact lo

theorem independent (dual : Dual (vector d + w) L c)
    (power : ∀ e : Word p q, (∃ u : (O K)ˣ, unitWord hz e = u^q) → Common w e) :
    ∀ e : Word p q, (∃ u : (O K)ˣ, unitWord hz e = u^q) → e = 0 := by
  intro e hyp
  apply recover dual _ (power e hyp)
  obtain ⟨u,eq⟩ := hyp
  refine congruence hz ne hl d e (↑(u⁻¹) : O K) 1
    (Nat.prime_iff_prime_int.mp hq.out).not_dvd_one ?_
  rw [eq,Units.val_pow_eq_pow_val,←mul_pow,Units.mul_inv,one_pow,Int.cast_one,sub_self]
  exact dvd_zero _

#print axioms recover
#print axioms congruence
#print axioms independent

end
end Proofs.Beal.VariableOrbitRayAuxKernel
