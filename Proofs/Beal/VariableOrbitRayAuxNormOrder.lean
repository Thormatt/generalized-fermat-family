module

public import Proofs.Beal.VariableOrbitRayAuxNormRead
public import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic

/-! # Residue degree of a primitive real cyclotomic trace -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxNormOrder
noncomputable section
set_option maxHeartbeats 600000
open Polynomial

variable {p ℓ f : ℕ} [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]
local notation "F" => ZMod ℓ
local notation "P" => ZMod p

def Signed (p ℓ n : ℕ) : Prop :=
  (ℓ : ZMod p)^n = 1 ∨ (ℓ : ZMod p)^n = -1

def First (p ℓ f : ℕ) : Prop :=
  0 < f ∧ Signed p ℓ f ∧ ∀ n : ℕ, 0 < n → Signed p ℓ n → f ≤ n

variable {M : Type*} [Field M] {z u : M}

def delta (z : M) := 2-(z+z⁻¹)

theorem same (hu : u ≠ 0) (hz : z ≠ 0) :
    delta u = delta z ↔ u = z ∨ u = z⁻¹ := by
  constructor
  · intro h
    rw [delta,delta,sub_right_inj] at h
    have eq : (u-z)*(u-z⁻¹) = 0 := by
      calc
        _ = u * ((u+u⁻¹)-(z+z⁻¹)) := by field_simp; ring
        _ = 0 := by rw [h,sub_self,mul_zero]
    rwa [mul_eq_zero,sub_eq_zero,sub_eq_zero] at eq
  rintro (rfl|rfl)
  · rfl
  simp only [delta,inv_inv,add_comm]

theorem nonzero (hz : IsPrimitiveRoot z p) : delta z ≠ 0 := by
  intro eq
  have h := (same (hz.ne_zero hp.out.ne_zero) (one_ne_zero : (1:M) ≠ 0)).mp
    (eq.trans (by simp [delta]; ring))
  exact hz.ne_one hp.out.one_lt (by simpa only [inv_one,or_self] using h)

theorem exponent (hz : IsPrimitiveRoot z p) (n : ℕ) :
    z^n = z ↔ (n : P) = 1 := by
  rw [← Nat.cast_one (R := P),ZMod.natCast_eq_natCast_iff]
  simpa only [pow_one,←hz.eq_orderOf] using
    ((hz.isOfFinOrder hp.out.ne_zero).pow_eq_pow_iff_modEq (n:=n) (m:=1))

theorem inverse (hz : IsPrimitiveRoot z p) (n : ℕ) :
    z^n = z⁻¹ ↔ (n : P) = -1 := by
  rw [←mul_eq_one_iff_eq_inv₀ (hz.ne_zero hp.out.ne_zero),←pow_succ,
    ←orderOf_dvd_iff_pow_eq_one,←hz.eq_orderOf,←ZMod.natCast_eq_zero_iff,
    Nat.cast_succ,eq_neg_iff_add_eq_zero]

theorem raised [CharP M ℓ] (z : M) (n : ℕ) :
    delta z ^ (ℓ^n) = delta (z^(ℓ^n)) := by
  rw [←iterateFrobenius_def ℓ n,delta,map_sub,map_ofNat,map_add,map_inv₀,
    iterateFrobenius_def,delta]

theorem signed [CharP M ℓ] (hz : IsPrimitiveRoot z p) (n : ℕ) :
    delta z ^ (ℓ^n) = delta z ↔ Signed p ℓ n := by
  have nz := hz.ne_zero hp.out.ne_zero
  rw [raised,same (pow_ne_zero _ nz) nz,exponent hz,inverse hz,Nat.cast_pow,Signed]

variable {L : Type*} [Field L] [Algebra (ZMod ℓ) L] {d : L}

theorem degree_dvd (ι : L →+* M) (hd : ι d = delta z)
    (hz : IsPrimitiveRoot z p) (hi : IsIntegral F d) (n : ℕ) :
    (minpoly F d).natDegree ∣ n ↔ Signed p ℓ n := by
  let : CharP M ℓ := charP_of_injective_ringHom (ι.comp (algebraMap F L)).injective ℓ
  have irr := minpoly.irreducible hi
  rw [irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,Nat.card_zmod,
    ←irr.dvd_iff_aeval_eq_zero (minpoly.aeval F d),map_sub,map_pow,aeval_X,sub_eq_zero,
    ←ι.injective.eq_iff,map_pow,hd,signed hz]

theorem degree (ι : L →+* M) (hd : ι d = delta z)
    (hz : IsPrimitiveRoot z p) (hi : IsIntegral F d) (first : First p ℓ f) :
    (minpoly F d).natDegree = f := by
  have period := degree_dvd ι hd hz hi
  exact le_antisymm (Nat.le_of_dvd first.1 ((period f).mpr first.2.1))
    (first.2.2 _ (minpoly.natDegree_pos hi) ((period _).mp dvd_rfl))

#print axioms signed
#print axioms degree_dvd
#print axioms degree

end
end Proofs.Beal.VariableOrbitRayAuxNormOrder
