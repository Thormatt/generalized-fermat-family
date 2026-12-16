module

public import Proofs.Beal.VariableOrbitSevenVirtual
import Mathlib.Tactic

/-! # Branch generators for two distinct odd primes

The axis scale leaves the factor -z modulo q-th powers. Raising z to
the inverse of q modulo p extracts the required root even if q is not
one modulo p. On either infinity branch the remaining factor is rational.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBranchUnit
noncomputable section
open VariableCusp VariableOrbitSevenVirtual
open VariableExclusion (powerClass)
set_option maxHeartbeats 900000

variable {p : ℕ} [hp : Fact p.Prime] {E : Type*} [Field E] {z : E}
  (ho : Odd p) (hz : IsPrimitiveRoot z p)

include hz in
theorem minus_ne : 1-z ≠ 0 := sub_ne_zero.mpr (hz.ne_one hp.out.one_lt).symm

include ho hz in
theorem plus_ne : 1+z ≠ 0 := by
  have h := minus_ne (hz.pow_of_coprime 2 ho.coprime_two_left)
  rw [show 1-z^2=(1-z)*(1+z) by ring] at h
  exact right_ne_zero_of_mul h

def H : Eˣ := Units.mk0 (1-z) (minus_ne hz)

abbrev H₂ := H (hz.pow_of_coprime 2 ho.coprime_two_left)

abbrev H₄ := H ((hz.pow_of_coprime 2 ho.coprime_two_left).pow_of_coprime 2
  ho.coprime_two_left)

def D : Eˣ := ((H hz ^ 2 * H₄ ho hz) / H₂ ho hz ^ 3)^2

theorem ratio : (↑(H hz/H₂ ho hz) : E) = (1+z)⁻¹ := by
  rw [Units.val_div_eq_div_val]
  change (1-z)/(1-z^2) = (1+z)⁻¹
  rw [show 1-z^2=(1-z)*(1+z) by ring,div_mul_eq_div_div,div_self (minus_ne hz),one_div]

theorem D_eq : (D ho hz:E) = ((1+z^2)/(1+z)^2)^2 := by
  have e : D ho hz = ((H hz/H₂ ho hz)^2 / (H₂ ho hz/H₄ ho hz))^2 := by
    unfold D
    congr 1
    simp only [div_eq_mul_inv,mul_inv,inv_inv,pow_succ,pow_zero,one_mul]
    ac_rfl
  rw [e,Units.val_pow_eq_pow_val,Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,
    ratio,ratio ho (hz.pow_of_coprime 2 ho.coprime_two_left),inv_pow,div_inv_eq_mul,
    mul_comm,←div_eq_mul_inv]

def disc (z : E) := 2-(z+z⁻¹)

include hz in
theorem disc_eq : (1-z)^2 = -z*disc z := by
  have h := hz.ne_zero hp.out.ne_zero
  rw [disc,neg_mul,mul_sub,mul_add,mul_inv_cancel₀ h]
  ring

include hz in
theorem disc_ne : disc z ≠ 0 := by
  intro h
  exact pow_ne_zero 2 (minus_ne hz) (by rw [disc_eq hz,h,mul_zero])

variable [CharZero E]

include hz in
theorem scale_ne (q : ℕ) (br : Branch) : 2 * br.scale p q (disc z) ≠ 0 := by
  have h2 : (2:E) ≠ 0 := two_ne_zero
  have h : (p:E) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  apply mul_ne_zero h2
  cases br with
  | axis => exact div_ne_zero (pow_ne_zero _ (disc_ne hz)) h2
  | unramified => exact div_ne_zero (pow_ne_zero _ h) h2
  | ramified => exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h)

def η (q : ℕ) (ho : Odd p) (hz : IsPrimitiveRoot z p) (br : Branch) : Eˣ :=
  Units.mk0 (((2 * beta p q z br)⁻¹)^2) (by
    rw [beta,←mul_assoc]
    exact pow_ne_zero 2 (inv_ne_zero
      (mul_ne_zero (scale_ne hz q br) (div_ne_zero (plus_ne ho hz) (minus_ne hz)))))

def constant (q : ℕ) (hz : IsPrimitiveRoot z p) (br : Branch) : Eˣ :=
  Units.mk0 (((2 * br.scale p q (disc z))⁻¹)^2)
    (pow_ne_zero 2 (inv_ne_zero (scale_ne hz q br)))

theorem infinity (q : ℕ) (br : Branch) :
    η q ho hz br = (H hz ^ 2 / H₂ ho hz)^2 * constant q hz br := by
  have e : H hz^2/H₂ ho hz = H hz * (H hz/H₂ ho hz) := by rw [sq,mul_div_assoc]
  apply Units.ext
  rw [e,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_mul,ratio]
  change ((2*(br.scale p q (disc z) * ((1+z)/(1-z))))⁻¹)^2 =
    ((1-z)*(1+z)⁻¹)^2 * ((2*br.scale p q (disc z))⁻¹)^2
  rw [←mul_assoc,mul_inv,inv_div,div_eq_mul_inv,mul_pow,mul_comm]

variable {q : ℕ} [hq' : Fact q.Prime] (hq : Odd q) (ne : p ≠ q)

include hz hq ne in
omit [CharZero E] in
theorem neg_root : ∃ u : E, u^q = -z := by
  have h : (q : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun d => ne (((Nat.dvd_prime hq'.out).mp d).resolve_left hp.out.ne_one)
  let n := ((q:ZMod p)⁻¹).val
  have e : n*q ≡ 1 [MOD p] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_one]
    simp only [n,ZMod.natCast_zmod_val,inv_mul_cancel₀ h]
  refine ⟨-(z^n),?_⟩
  rw [hq.neg_pow,←pow_mul,pow_eq_pow_of_modEq e hz.pow_eq_one,pow_one]

variable {L : Type*} [Field L]

omit [CharZero E] in
theorem class_eq {x y : Lˣ} :
    powerClass q x = powerClass q y ↔ ∃ t : L, (x:L) = (y:L) * t^q := by
  rw [←div_eq_one,←_root_.map_div (powerClass q) x y,VariableDetection.trivial_iff,
    Units.val_div_eq_div_val]
  exact exists_congr (fun t => by rw [div_eq_iff y.ne_zero,mul_comm])

include hq ne in
theorem axis :
    powerClass q (η q ho hz .axis) = powerClass q ((H hz / H₂ ho hz)^2) := by
  obtain ⟨u,hu⟩ := neg_root hz hq ne
  apply class_eq.mpr
  refine ⟨u/disc z,?_⟩
  rw [Units.val_pow_eq_pow_val,ratio]
  change ((2 * ((disc z)^((q-1)/2+1)/2 * ((1+z)/(1-z))))⁻¹)^2 = _
  rw [←mul_assoc,mul_div_cancel₀ _ (two_ne_zero : (2:E) ≠ 0),mul_inv,inv_div,
    mul_pow,div_pow,disc_eq hz,←inv_pow,←pow_mul,div_pow,hu]
  have h : (disc z^(((q-1)/2+1)*2))⁻¹ * disc z = (disc z^q)⁻¹ := by
    have k : ((q-1)/2+1)*2=q+1 := by obtain ⟨i,rfl⟩ := hq; omega
    rw [k,pow_succ (disc z) q,mul_inv,mul_assoc,inv_mul_cancel₀ (disc_ne hz),mul_one]
  rw [div_eq_mul_inv,div_eq_mul_inv,←h]
  simp only [inv_pow]
  ring

#print axioms D_eq
#print axioms infinity
#print axioms neg_root
#print axioms axis
end
end Proofs.Beal.VariableOrbitBranchUnit
