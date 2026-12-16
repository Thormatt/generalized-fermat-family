module

public import Proofs.Beal.VariableOrbitFiveDigits
import Mathlib.Tactic

/-! # Uniqueness of the folded digit vector modulo constants -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFiveUnique
open scoped Fin.CommRing
open Finset VariableFoldedMatrix
open VariableOrbitRayUnitDual (Dual)
open VariableOrbitRayUnitFold (vector)
noncomputable section
set_option maxHeartbeats 1100000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (ne : q ≠ p) (c d : DigitData p q)

theorem difference (i : Fin p) :
    c.d i-d.d i = c.d (i-Fin.ofNat p q)-d.d (i-Fin.ofNat p q) := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q:ℤ) ≠ 0)
  linear_combination c.digit_eq i - d.digit_eq i

include ne

theorem all (i : Fin p) : c.d i-d.d i = c.d 0-d.d 0 := by
  have loop (n : ℕ) : c.d ((n:Fin p)*Fin.ofNat p q)-d.d ((n:Fin p)*Fin.ofNat p q) =
      c.d 0-d.d 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [difference c d,Nat.cast_succ,add_mul,one_mul,add_sub_cancel_right,ih]
  have nz : (q:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp.out hq.out]
    exact Ne.symm ne
  let x := ZMod.finEquiv p i / (q:ZMod p)
  have rep : (x.val:Fin p)*Fin.ofNat p q=i := by
    apply (ZMod.finEquiv p).injective
    rw [Fin.ofNat_eq_cast,map_mul,map_natCast,map_natCast,ZMod.natCast_zmod_val]
    exact div_mul_cancel₀ _ nz
  simpa only [rep] using loop x.val

theorem translate (x : ZMod p) :
    vector c x = vector d x + ((c.d 0-d.d 0:ℤ):ZMod q) := by
  rw [←sub_eq_iff_eq_add',vector,vector,←Int.cast_sub,all ne c d]

theorem transfer {L : ZMod p → ZMod q} {b : ZMod q}
    (ok : Dual (vector d) L b) : Dual (vector c) L b := by
  refine ⟨ok.zero,ok.total,fun j nj => ?_⟩
  simp_rw [translate ne c d,mul_add,sum_add_distrib,←sum_mul,ok.total,zero_mul,add_zero]
  exact ok.coeff j nj

#print axioms all
#print axioms transfer

end
end Proofs.Beal.VariableOrbitFiveUnique
