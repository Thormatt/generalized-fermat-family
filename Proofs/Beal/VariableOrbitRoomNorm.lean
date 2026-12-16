module

public import Proofs.Beal.VariableOrbitRoomLog
import Mathlib.Tactic

/-! # Every nonconstant frequency of the histogram has the Jacobi norm -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomNorm
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRoomLog (character hist jacobi reaches)
open VariableOrbitJacobi (J)
variable {N ℓ : ℕ} [NeZero N] [large : Fact (1<N)] [hl : Fact ℓ.Prime] {r : ZMod ℓ}
    (hr : IsPrimitiveRoot r N) {K : Type*} [Field K] {z : K} (hz : z^N=1)

omit large in
theorem invert (hz' : (z⁻¹)^N=1) : character hr hz' = (character hr hz)⁻¹ := by
  apply MulChar.ext
  intro x
  rw [MulChar.inv_apply_eq_inv',VariableOrbitRoomLog.apply hr hz' x x.ne_zero,
    VariableOrbitRoomLog.apply hr hz x x.ne_zero,inv_pow]

include hz in
theorem nontrivial (nz : z ≠ 1) (a : ℕ) (ha : IsUnit (a:ZMod N)) :
    z^a ≠ 1 := by
  let b := (a:ZMod N)⁻¹
  have e : a*b.val % N = 1 := by
    have eq : ((a*b.val:ℕ) : ZMod N) = 1 := by
      rw [Nat.cast_mul,ZMod.natCast_zmod_val]
      exact ZMod.mul_inv_of_unit _ ha
    have v := congrArg ZMod.val eq
    rwa [ZMod.val_natCast,ZMod.val_one] at v
  intro eq
  apply nz
  have t : z^(a*b.val) = 1 := by rw [pow_mul,eq,one_pow]
  rwa [pow_eq_pow_mod _ hz,e,pow_one] at t

theorem chr (nz : z ≠ 1) (a : ℕ) (ha : IsUnit (a:ZMod N)) :
    character hr hz ^ a ≠ 1 := by
  obtain ⟨x,hx⟩ := reaches hr
  intro he
  have v := congrArg (fun f : MulChar (ZMod ℓ) K => f x) he
  rw [MulChar.one_apply_coe,MulChar.pow_apply_coe,VariableOrbitRoomLog.apply hr hz x x.ne_zero,
    hx,ZMod.val_one,pow_one] at v
  exact nontrivial hz nz a ha v

variable (k : (ZMod N)ˣ) (hk : IsUnit ((k:ZMod N)+1))
include hk hr hz in
theorem norm [CharZero K] (nz : z ≠ 1) :
    J (hist hr k) z * J (hist hr k) z⁻¹ = (ℓ:K) := by
  have hv : (z⁻¹)^N=1 := by rw [inv_pow,hz,inv_one]
  have h1 : character hr hz ≠ 1 := by
    simpa using chr hr hz nz 1 (by simp)
  have h2 := chr hr hz nz (k:ZMod N).val (by rw [ZMod.natCast_zmod_val];exact k.isUnit)
  have h3 : character hr hz * (character hr hz ^ (k:ZMod N).val) ≠ 1 := by
    rw [←pow_succ']
    exact chr hr hz nz _ (by rw [Nat.cast_succ,ZMod.natCast_zmod_val];exact hk)
  have diff : ringChar K ≠ ringChar (ZMod ℓ) := by
    rw [ringChar.eq K 0,ZMod.ringChar_zmod_n]
    exact hl.out.ne_zero.symm
  rw [jacobi hr hz,jacobi hr hv,invert hr hz hv,inv_pow,
    jacobiSum_mul_jacobiSum_inv diff h1 h2 h3,ZMod.card]

theorem total [CharZero K] (k : (ZMod N)ˣ) : J (hist hr k) (1:K) = (ℓ:K)-2 := by
  have hh : (1:K)^N=1 := one_pow _
  have cc : character hr hh = 1 := by
    apply MulChar.ext
    intro x
    rw [VariableOrbitRoomLog.apply hr hh x x.ne_zero,one_pow,MulChar.one_apply_coe]
  rw [jacobi hr hh,cc,one_pow,jacobiSum_one_one,ZMod.card]

#print axioms norm
#print axioms total

end
end Proofs.Beal.VariableOrbitRoomNorm
