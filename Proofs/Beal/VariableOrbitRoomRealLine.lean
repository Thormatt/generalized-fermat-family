module

public import Proofs.Beal.VariableOrbitRoomRealDefect
import Mathlib.Tactic

/-! # The real Bernoulli defect cannot have dimension one on the gcd-two family -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomRealLine
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Finset MonoidAlgebra
open VariableOrbitProgressionConvolution (R z z_sq coeff_pack)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitUniversalAlgebra (P T z_T)
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitRoomRealDefect (score Space vec scalar mk)
set_option synthInstance.maxHeartbeats 200000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "F" => ZMod q
local notation "U" => (ZMod p)ˣ

omit hp hq in
private theorem half {d : ℕ} (size : 2*d = p-1) (odd : Odd d)
    (gcd : Nat.gcd (p-1) (q-1) = 2) : d.Coprime (q-1) := by
  have dv : d ∣ p-1 := size ▸ dvd_mul_left d 2
  have g : Nat.gcd d (q-1) ∣ 2 := by
    rw [←gcd]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left d _).trans dv) (Nat.gcd_dvd_right d _)
  exact Nat.eq_one_of_dvd_coprimes odd.coprime_two_right (Nat.gcd_dvd_left _ _) g

/-- The half-order power of every translation is the identity on the even part. -/
private theorem period {d : ℕ} (size : 2*d = p-1) (u : U) :
    (single u (1:F))^d * P p q = P p q := by
  have sq : ((u^d:U) : ZMod p)^2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm d 2, size, ← ZMod.card_units,
      pow_card_eq_one, Units.val_one]
  rw [single_pow, one_pow]
  have choices : u^d = 1 ∨ u^d = -1 := (sq_eq_one_iff.mp sq).imp Units.ext Units.ext
  rcases choices with e|e
  · rw [e, ← one_def, one_mul]
  · rw [e]
    change z p q * P p q = P p q
    rw [P,mul_sub,mul_add,mul_one,z_sq,mul_left_comm _ 2,z_T,add_comm (z p q)]

private theorem total (cop : (p:F) ≠ 1) :
    (∑ u : U, single u (1:F)) * P p q = 0 := by
  have h : (∑ u : U, single u (1:F)) = ((p:F)-1) • T p q := by
    apply MonoidAlgebra.ext
    ext j
    rw [coeff_smul_apply, T, coeff_pack, smul_eq_mul, mul_inv_cancel₀ (sub_ne_zero.mpr cop)]
    simp [coeff_sum,coeff_single]
  rw [h,smul_mul_assoc,mul_comm (T p q),VariableOrbitUniversalReal.product_zero cop,smul_zero]

private theorem fixed {S : Type} [CommRing S] [Algebra F S] {d : ℕ} (hd : 0 < d)
    (cop : d.Coprime (q-1)) {u v : S} (nz : v ≠ 0) (per : u^d * v = v)
    (line : ∃ c : F, c • v = u*v) : u*v = v := by
  obtain ⟨c,h⟩ := line
  have powers (n : ℕ) : c^n • v = u^n * v := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul,one_mul]
    | succ n ih =>
      rw [pow_succ, mul_smul, h, ← mul_smul_comm, ih, pow_succ', mul_assoc]
  have cd : c^d = 1 := smul_left_injective F nz ((powers d).trans (per.trans (one_smul _ _).symm))
  have ne : c ≠ 0 := fun e => zero_ne_one ((zero_pow hd.ne').symm.trans (e ▸ cd))
  have cq := ZMod.pow_card_sub_one_eq_one ne
  have one : c = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
    (orderOf_dvd_of_pow_eq_one cd) (orderOf_dvd_of_pow_eq_one cq))
  rw [←h,one,one_smul]

theorem two (a : Preliminary p q) (gcd : Nat.gcd (p-1) (q-1) = 2)
    (bad : ¬ row p q (q-1) ∣ P p q) : 2 ≤ score p q := by
  have nz := (VariableOrbitRoomRealDefect.vec_zero p q).not.mpr bad
  have pos := (VariableOrbitRoomRealDefect.zero_iff p q).not.mpr bad
  by_contra! small
  have one : score p q = 1 := by omega
  have cop := half a.size a.degree gcd
  have act (u : U) : mk p q (single u 1) * vec p q = vec p q := by
    have eq := congrArg (mk p q) (period (q:=q) a.size u)
    rw [map_mul,map_pow] at eq
    exact fixed (S:=Space p q) (u:=mk p q (single u 1)) (v:=vec p q)
      (by have := a.size; have := a.big; omega) cop nz eq (scalar p q one _)
  have t := total a.cop
  rw [sum_mul] at t
  have eq := congrArg (mk p q) t
  simp only [map_sum,map_mul,map_zero] at eq
  change ∑ u : U, mk p q (single u 1) * vec p q = 0 at eq
  rw [sum_congr rfl (fun i _ => act i),sum_const,card_univ,ZMod.card_units] at eq
  have vanish : ((p:F)-1) • vec p q = 0 := by
    rw [← Nat.cast_one (R:=F),← Nat.cast_sub hp.out.one_le,Nat.cast_smul_eq_nsmul]
    exact eq
  exact (smul_ne_zero (sub_ne_zero.mpr a.cop) nz) vanish

#print axioms two

end
end Proofs.Beal.VariableOrbitRoomRealLine
