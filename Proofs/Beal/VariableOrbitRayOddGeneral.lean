module

public import Proofs.Beal.VariableOrbitRayOddReduced
import Mathlib.Tactic

/-! # Orbit coefficients and their trace for either prime ordering

The coefficient at one is automatically visible in short odd degree.
No coprimality with p−1 is needed for this step.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOddGeneral
open Finset VariableOrbitRayOrbitSum
open VariableOrbitRayFourier (residue oddPart)
open VariableOrbitRayOddTrace (weight)
open VariableOrbitRayObstruction (Relations centered)
open VariableOrbitRayWildAxis (ray map_ray)
noncomputable section
set_option maxHeartbeats 1200000

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q

theorem away (ne : p≠q) : (q:P)≠0 := by
  rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_prime hq.out]
  exact not_or.mpr ⟨hp.out.ne_one,ne⟩

private theorem strict {r : ℕ} (odd : Odd d) (short : d<q) (small : r<d) :
    2*(r:Q) ≠ (d:Q) := by
  intro eq
  have e : ((2*r:ℕ):Q)=(d:Q) := by simpa using eq
  have h := congrArg ZMod.val e
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt short] at h
  obtain ⟨u,eu⟩ := odd
  by_cases n : 2*r<q
  · rw [Nat.mod_eq_of_lt n] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : q≤2*r), Nat.mod_eq_of_lt (by omega : 2*r-q<q)] at h
    omega

theorem coefficient (large : 2<p) (ne : p≠q) (odd : Odd d) (short : d<q)
    (fixed : (q:P)^d=1) : orbit q d (1:P)≠0 := by
  by_cases v : (q:P)=1
  · have lt : p<q := by
      by_contra! le
      have h := congrArg ZMod.val v
      rw [ZMod.val_natCast,ZMod.val_one,Nat.mod_eq_of_lt (lt_of_le_of_ne le ne.symm)] at h
      exact hq.out.ne_one h
    exact VariableOrbitRayOddTrace.coefficient large lt odd short fixed
  let a := (q:P)⁻¹
  have an : a ≠ 0 := inv_ne_zero (away ne)
  have non : a ≠ 1 := inv_ne_one.mpr v
  have s : ∑ h ∈ range d, a^h=0 :=
    (mul_eq_zero.mp ((mul_geom_sum a d).trans (sub_eq_zero.mpr
      (by rw [show a=(q:P)⁻¹ from rfl,inv_pow,fixed,inv_one])))).resolve_left (sub_ne_zero.mpr non)
  let N := ∑ h ∈ range d, (a^h).val
  have div : p ∣ N := by
    rw [←ZMod.natCast_eq_zero_iff]
    simpa only [N,Nat.cast_sum,ZMod.natCast_zmod_val] using s
  have bound : N < p*d := by
    calc
      N < ∑ _h ∈ range d, p :=
        sum_lt_sum_of_nonempty (nonempty_range_iff.mpr odd.pos.ne')
          (fun h _ => (a^h).val_lt)
      _ = p*d := by simp [Nat.mul_comm]
  obtain ⟨r,er⟩ := div
  have hr : r<d := lt_of_mul_lt_mul_left' (er ▸ bound)
  have e : orbit q d (1:P) = (p:Q)*(2*r-d) := by
    have eq (h : ℕ) : oddPart q (1/(q:P)^h)=2*((a^h).val:Q)-p := by
      rw [one_div,←inv_pow]
      exact weight (pow_ne_zero _ an)
    simp only [orbit,eq,sum_sub_distrib,←mul_sum,←Nat.cast_sum,sum_const,card_range,
      nsmul_eq_mul]
    rw [show (∑ h ∈ range d, (a^h).val)=p*r from er]
    simp only [Nat.cast_mul,Nat.cast_id]
    ring
  rw [e]
  exact mul_ne_zero ((ZMod.natCast_eq_zero_iff _ _).not.mpr
    (hq.out.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq.out hp.out).mpr ne.symm))) (sub_ne_zero.mpr (strict odd short hr))

theorem center (ne : p≠q) {v : ZMod p → ZMod q} (h : Relations v) (d : ℕ)
    (b : P) (nb : b≠0) : ∑ i : P, orbit q d i*v (b*i)=0 := by
  simp only [orbit,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have n := pow_ne_zero j (away ne)
  rw [← Equiv.sum_comp (Equiv.mulRight₀ ((q:P)^j) n)]
  refine Eq.trans ?_ (centered h _ (mul_ne_zero nb n))
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.mulRight₀_apply,mul_div_cancel_right₀ _ n]
  rw [mul_comm i,mul_assoc]


variable {K : Type*} [Field K] [Algebra (ZMod q) K] {w : K}
local notation "f" => algebraMap (ZMod q) K

theorem moved (hw : IsPrimitiveRoot w p) (ne : p≠q) (u : P) (h : ℕ) :
    ∑ i : P, f (oddPart q (i/(q:P)^h)) * phase w (u*i) =
      -(p:K)*ray ((phase w u)^(q^h)) := by
  have n := pow_ne_zero h (away ne)
  rw [← Equiv.sum_comp (Equiv.mulRight₀ ((q:P)^h) n)]
  have e : phase w (u*(q:P)^h) = (phase w u)^(q^h) := by
    rw [mul hw.pow_eq_one,phase,← Nat.cast_pow,ZMod.val_natCast]
    exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (by rw [phase,pow_right_comm,
      hw.pow_eq_one,one_pow])
  rw [←e,←row (q:=q) hw]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.mulRight₀_apply,mul_div_cancel_right₀ _ n]
  rw [mul_comm i,mul_assoc]

variable [Finite K]

theorem trace_row (hw : IsPrimitiveRoot w p) (ne : p≠q) (u : P) :
    ∑ i : P, f (orbit q (Module.finrank Q K) i) * phase w (u*i) =
      -(p:K)* f (traced q w u) := by
  have : CharP K q := charP_of_injective_ringHom (algebraMap Q K).injective q
  simp only [orbit,map_sum,sum_mul,traced,FiniteField.algebraMap_trace_eq_sum_pow,Nat.card_zmod]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [moved hw ne,←iterateFrobenius_def,←iterateFrobenius_def,map_ray]


#print axioms coefficient
#print axioms center
#print axioms moved
#print axioms trace_row
end
end Proofs.Beal.VariableOrbitRayOddGeneral
