module

public import Proofs.Beal.VariableOrbitCMKernel
import Mathlib.Tactic

/-! # Eliminating the conductor-p fiber sum from the integral kernel -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMBlock
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open Finset
open VariableAwayFields (Range exponent)
open VariableOrbitCMGroupDet (conv)
open VariableOrbitCMProjection (H matrix)
open VariableOrbitCMFloor (t)
open VariableOrbitCMPure (s)
open VariableOrbitCMKernel (x fold delta kernel)

/-- The q positions in one residue class modulo p run through all residues
modulo q, including the unique multiple of q. -/
private theorem rectangle {p q a : ℕ} (hp : 0<p) (hq : 0<q) (co : p.Coprime q)
    {J : Type*} [Fintype J] (size : Fintype.card J = q)
    (y : J → ℕ) (small : ∀ i, y i < p*q)
    (same : ∀ i, y i % p = a) (inj : Function.Injective y) :
    2 * (∑ i, y i / q) = 2*a + (p-1)*(q-1) := by
  let b : J → Fin q := fun i => ⟨y i / p, (Nat.div_lt_iff_lt_mul hp).mpr
    ((small i).trans_eq (mul_comm _ _))⟩
  let r : J → Fin q := fun i => ⟨y i % q, Nat.mod_lt _ hq⟩
  have hb : Function.Bijective b := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨?_,size.trans (Fintype.card_fin q).symm⟩
    intro i j eq
    have eq' : y i / p = y j / p := congrArg Fin.val eq
    exact inj ((Nat.modEq_iff_eq_of_div_eq eq').mp ((same i).trans (same j).symm))
  have hr : Function.Bijective r := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨?_,size.trans (Fintype.card_fin q).symm⟩
    intro i j eq
    have eq' : y i ≡ y j [MOD q] := congrArg Fin.val eq
    have both : y i ≡ y j [MOD p*q] :=
      (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨(same i).trans (same j).symm,eq'⟩
    exact inj (both.eq_of_lt_of_lt (small i) (small j))
  let S := ∑ j ∈ range q, j
  have sum (f : J → Fin q) (hf : Function.Bijective f) : ∑ i, (f i).val = S := by
    exact (Fintype.sum_bijective f hf _ Fin.val (fun _ => rfl)).trans
      (Fin.sum_univ_eq_sum_range (fun j => j) q)
  have hp' : ∑ i, y i = q*a + p*S := by
    have step (i : J) : y i = a + p*(b i).val := by
      simpa only [b,same i] using (Nat.mod_add_div (y i) p).symm
    simp_rw [step, sum_add_distrib,← mul_sum,sum b hb,sum_const,card_univ,size,smul_eq_mul]
  have hq' : ∑ i, y i = S + q*(∑ i, y i / q) := by
    have step (i : J) : y i = (r i).val + q*(y i / q) := (Nat.mod_add_div _ _).symm
    calc
      _ = ∑ i, ((r i).val + q*(y i / q)) := sum_congr rfl (fun i _ => step i)
      _ = _ := by rw [sum_add_distrib, ← mul_sum, sum r hr]
  apply Nat.mul_left_cancel hq
  apply Nat.add_left_cancel (n:=2*S)
  calc
    _ = 2 * (S + q*∑ i, y i / q) := by ring
    _ = 2 * (q*a + p*S) := by rw [← hq',hp']
    _ = 2*S + q*(2*a) + (p-1)*(S*2) := by
      nth_rw 1 [show p * S = ((p-1)+1)*S from by rw [Nat.sub_add_cancel hp]]
      ring
    _ = _ := by rw [show S*2 = q*(q-1) from sum_range_id_mul_two q]; ring

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)
local notation "U" => (ZMod (p*q))ˣ

/-- The removed multiple of q is q times this residue. -/
def missing (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (u : (ZMod (p*q))ˣ) : ℕ :=
  (((u:ZMod (p*q)).val:ZMod p) / q).val

private def lift (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (u : (ZMod (p*q))ˣ) :
    Option (H p q) → ℕ
  | none => missing p q u * q
  | some v => ((u / v.val : (ZMod (p*q))ˣ) : ZMod (p*q)).val

private theorem full {n m : ℕ} [NeZero n] [NeZero m] (dv : m ∣ n)
    (u : (ZMod n)ˣ) :
    (ZMod.unitsMap dv u : ZMod m) = ((u:ZMod n).val:ZMod m) := by
  rw [ZMod.unitsMap_val, ZMod.cast_eq_val]

private theorem injective (u : U) : Function.Injective (lift p q u) := by
  have different (v : H p q) : lift p q u none ≠ lift p q u (some v) := by
    intro eq
    have dv : q ∣ ((u / v.val : U):ZMod (p*q)).val := by
      change q ∣ lift p q u (some v)
      rw [← eq, lift]
      exact dvd_mul_left _ _
    have nq := (ZMod.unitsMap (dvd_mul_left q p) (u / v.val)).ne_zero
    rw [full] at nq
    exact nq ((ZMod.natCast_eq_zero_iff _ _).mpr dv)
  rintro (_|v) (_|w) eq
  · rfl
  · exact (different w eq).elim
  · exact (different v eq.symm).elim
  · have eq' : u / v.val = u / w.val := Units.ext (ZMod.val_injective _ eq)
    exact congrArg some (Subtype.ext (div_right_injective eq'))

include h in
private theorem same (u : U) (v : Option (H p q)) :
    lift p q u v % p = (u:ZMod (p*q)).val % p := by
  change lift p q u v ≡ (u:ZMod (p*q)).val [MOD p]
  rw [← ZMod.natCast_eq_natCast_iff]
  cases v with
  | none =>
    have nq : (q:ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro dv
      exact ((Nat.dvd_prime hq.out).mp dv).elim hp.out.ne_one h.ne.symm
    rw [lift,missing,Nat.cast_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ nq]
  | some v =>
    rw [lift,← full (dvd_mul_right p q),← full (dvd_mul_right p q),map_div,
      show ZMod.unitsMap (dvd_mul_right p q) v.val = 1 from v.property,div_one]

include h in
theorem fiber (u : U) :
    (∑ v : H p q, t q (u / v.val)) =
      s p u + (((p:ℤ)-1)*((q:ℤ)-1))/2 - missing p q u := by
  have size : Fintype.card (Option (H p q)) = q := by
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card,VariableOrbitCMPure.size h,
      Nat.sub_add_cancel hq.out.one_le]
  have small (v : Option (H p q)) : lift p q u v < p*q := by
    cases v with
    | none => exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hq.out.pos
    | some _ => exact ZMod.val_lt _
  have eq := rectangle hp.out.pos hq.out.pos
    ((Nat.coprime_primes hp.out hq.out).mpr h.ne.symm) size
    (lift p q u) small (same h u) (injective u)
  rw [Fintype.sum_option, lift, Nat.mul_div_cancel _ hq.out.pos] at eq
  have step : 2 * ((missing p q u:ℤ) + ∑ v : H p q, t q (u / v.val)) =
      2 * s p u + ((p:ℤ)-1)*((q:ℤ)-1) := by
    simpa only [t,s,lift,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_sum,
      Nat.cast_sub hp.out.one_le, Nat.cast_sub hq.out.one_le,Nat.cast_one] using
      congrArg (Nat.cast : ℕ → ℤ) eq
  omega

def cheap (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (u : (ZMod (p*q))ˣ) : ℤ :=
  ((q:ℤ)-1)*t q u + missing p q u

include h in
theorem simplify (u : U) :
    x p q u = cheap p q u - (((p:ℤ)-1)*((q:ℤ)-1))/2 := by
  rw [x,fiber h,cheap]
  ring

def row (u : U) : ℤ :=
  4 * delta u + fold h (fun v => cheap p q v - delta v) u

theorem kernel_eq : kernel h = row h := by
  funext u
  simp only [kernel, row, VariableOrbitCMKernel.fold, simplify h]
  ring

theorem matrix_eq : matrix h (t q) (s p) = conv (row h) := by
  rw [VariableOrbitCMKernel.matrix_eq, kernel_eq]

#print axioms fiber
#print axioms simplify
#print axioms kernel_eq
#print axioms matrix_eq

end
end Proofs.Beal.VariableOrbitCMBlock
