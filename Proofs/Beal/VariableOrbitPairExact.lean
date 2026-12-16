module

public import Proofs.Beal.VariableOrbitPairResidue
public import Proofs.Beal.VariableOrbitReverseMobius
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # From uniform subgroup discrepancy to every exact multiplicative order -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairExact
noncomputable section

open Finset ArithmeticFunction
open scoped Classical
open VariableOrbitReverseMobius (tally roots invert)
open VariableOrbitPairUnits (count)
open VariableOrbitPairResidue (spread)
set_option maxHeartbeats 1600000

variable {p d : ℕ} [hp : Fact p.Prime] {B : ℝ}
local notation "P" => ZMod p
local notation "U" => (ZMod p)ˣ

def group (p k : ℕ) [Fact p.Prime] : Subgroup (ZMod p)ˣ where
  carrier := {x | (x:ZMod p)^k=1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [Units.val_mul,mul_pow,hx,hy,one_mul]
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [Units.val_inv_eq_inv_val,inv_pow,hx,inv_one]

private theorem unit {x : P} {k : ℕ} (pos : 0<k) (eq : x^k=1) : x≠0 := by
  rintro rfl
  rw [zero_pow pos.ne'] at eq
  exact zero_ne_one eq

theorem samples (Q : Finset ℕ) {k : ℕ} (pos : 0<k) :
    roots Q (fun n => (n:P)) k = count Q (group p k) := by
  unfold roots count
  apply congrArg Finset.card
  ext n
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    exact ⟨Units.mk0 _ (unit pos h),h,rfl⟩
  rintro ⟨x,h,e⟩
  rw [←e]
  exact h

theorem subgroup {k : ℕ} (pos : 0<k) :
    roots univ (id : P → P) k = (↑(group p k) : Set U).toFinset.card := by
  symm
  unfold roots
  apply card_bij (fun (x : U) _ => (x:P))
  · exact fun x h => mem_filter.mpr ⟨mem_univ _,Set.mem_toFinset.mp h⟩
  · exact fun _ _ _ _ eq => Units.ext eq
  intro x h
  have e : x^k=1 := (mem_filter.mp h).2
  exact ⟨Units.mk0 x (unit pos e),Set.mem_toFinset.mpr e,rfl⟩

theorem full (dvd : d ∣ p-1) :
    tally univ (id : P → P) d = d.totient := by
  have pos := Nat.pos_of_dvd_of_pos dvd (Nat.sub_pos_of_lt hp.out.one_lt)
  have e := IsCyclic.card_orderOf_eq_totient (α:=U)
    (show d ∣ Fintype.card U by rwa [ZMod.card_units])
  rw [←e]
  symm
  unfold tally
  apply card_bij (fun (x : U) _ => (x:P))
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _,by simpa [orderOf_units] using (mem_filter.mp hu).2⟩
  · exact fun _ _ _ _ eq => Units.ext eq
  intro x hx
  have ord : orderOf x=d := (mem_filter.mp hx).2
  have nz : x≠0 := by
    rintro rfl
    rw [orderOf_zero] at ord
    omega
  exact ⟨Units.mk0 x nz,mem_filter.mpr ⟨mem_univ _,
    by rw [←orderOf_units];exact ord⟩,rfl⟩

theorem estimate (Q : Finset ℕ) (nn : 0≤B)
    (loss : ∀ H : Subgroup U, |(count Q H:ℝ) - ((H : Set U).toFinset.card:ℝ) *
      (((Q.erase p).card:ℝ) / ((p-1:ℕ):ℝ))| ≤ B)
    (dvd : d ∣ p-1) :
    |(#{n ∈ Q | orderOf ((n:ℕ):P)=d}:ℝ) - (d.totient:ℝ) *
      (((Q.erase p).card:ℝ) / ((p-1:ℕ):ℝ))| ≤ (d.divisors.card:ℝ)*B := by
  let m := ((Q.erase p).card:ℝ) / ((p-1:ℕ):ℝ)
  have pos := Nat.pos_of_dvd_of_pos dvd (Nat.sub_pos_of_lt hp.out.one_lt)
  change |(tally Q (fun n => (n:P)) d:ℝ) - (d.totient:ℝ)*m| ≤ _
  rw [←full dvd,invert _ _ pos,invert _ _ pos,sum_mul,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i hi
  have pd := Nat.div_pos (Nat.le_of_dvd pos (Nat.dvd_of_mem_divisors hi))
    (Nat.pos_of_mem_divisors hi)
  rw [samples Q pd,subgroup pd,mul_assoc,←mul_sub,abs_mul]
  have mo : |(moebius i:ℝ)| ≤ 1 := by
    exact_mod_cast (abs_moebius_le_one (n:=i))
  exact (mul_le_mul_of_nonneg_left (loss (group p (d/i))) (abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right mo nn).trans_eq (one_mul _))

theorem bound (Q : Finset ℕ) (pr : ∀ n ∈ Q, n.Prime)
    (nn : 0≤B) (small : spread Q p ≤ B^4) (dvd : d ∣ p-1) :
    |(#{n ∈ Q | orderOf ((n:ℕ):P)=d}:ℝ) - (d.totient:ℝ) *
      (((Q.erase p).card:ℝ) / ((p-1:ℕ):ℝ))| ≤ ((p-1).divisors.card:ℝ)*B := by
  refine (estimate Q nn ?_ dvd).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card
      (Nat.divisors_subset_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt).ne' dvd))) nn)
  intro H
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) nn (by decide : 4≠0)).mp
  rw [←abs_pow,abs_of_nonneg (by positivity)]
  exact (VariableOrbitPairResidue.bound Q pr H).trans small

#print axioms full
#print axioms estimate
#print axioms bound

end
end Proofs.Beal.VariableOrbitPairExact
