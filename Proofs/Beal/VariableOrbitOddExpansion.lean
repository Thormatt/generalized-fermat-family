module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! # Exact first-order product expansion with one denominator per label -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddExpansion
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
variable {R : Type*} [CommRing R]

def digit (S : Finset ℕ) (B V : ℕ → R) :=
  ∑ i ∈ S, V i * ∏ j ∈ S.erase i, B j

theorem add_one (B V : ℕ → R) {i : ℕ} {S : Finset ℕ} (hi : i ∉ S) :
    digit (insert i S) B V = V i * (∏ j ∈ S, B j) + B i * digit S B V := by
  rw [digit,digit,sum_insert hi,erase_insert hi,mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [erase_insert_of_ne (show i ≠ j by rintro rfl; contradiction),prod_insert
      (fun h => hi (mem_of_mem_erase h))]
  ring

variable {t : R} (zero : t^2=0)

include zero
theorem expansion (S : Finset ℕ) (B V : ℕ → R) :
    (∏ i ∈ S, (B i + t * V i)) = (∏ i ∈ S, B i) + t * digit S B V := by
  induction S using Finset.induction_on with
  | empty => simp [digit]
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,ih,add_one _ _ hi]
    linear_combination V i * digit S B V * zero

theorem entry (n : ℕ) (b v : R) :
    (b+t*v)^n*b = b^n*(b+t*((n:R)*v)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih,pow_succ, Nat.cast_succ]
    linear_combination (b^n * (n:R) * v^2) * zero

theorem product (S : Finset ℕ) (A B V : ℕ → R) (e : ℕ → ℕ)
    (h : ∀ i ∈ S, A i - B i = t * V i) :
    ((∏ i ∈ S, (A i)^(e i)) - ∏ i ∈ S, (B i)^(e i)) * (∏ i ∈ S, B i) =
    (∏ i ∈ S, (B i)^(e i)) * (t * digit S B (fun i => (e i:R)*V i)) := by
  have eq : ∀ i ∈ S, A i ^ e i * B i = B i ^ e i * (B i + t * ((e i:R)*V i)) := by
    intro i hi
    rw [show A i = B i + t * V i by linear_combination h i hi]
    exact entry zero _ _ _
  rw [sub_mul,←prod_mul_distrib,prod_congr rfl eq,prod_mul_distrib,
    expansion zero S B (fun i => (e i:R)*V i)]
  ring

omit zero in
theorem coprime_prod (S : Finset ℕ) (B : ℕ → R) (e : ℕ → ℕ)
    (h : ∀ i ∈ S, IsCoprime t (B i)) : IsCoprime t (∏ i ∈ S, B i ^ e i) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty];exact ⟨0,1,by simp⟩
  | @insert i S hi ih =>
    rw [prod_insert hi]
    exact ((h i (mem_insert_self i S)).pow_right).mul_right (ih (fun j hj => h j (mem_insert_of_mem hj)))

omit zero in
theorem extract [IsDomain R] (nt : t ≠ 0) (S : Finset ℕ) (A B V : ℕ → R) (e : ℕ → ℕ)
    (h : ∀ i ∈ S, A i - B i = t * V i)
    (hb : ∀ i ∈ S, IsCoprime t (B i))
    (eq : t^2 ∣ (∏ i ∈ S, A i^e i) - ∏ i ∈ S, B i^e i) :
    t ∣ digit S B (fun i => (e i:R)*V i) := by
  let I := Ideal.span {t^2}
  let r := Ideal.Quotient.mk I
  have hzero : r t ^ 2 = 0 := by
    rw [←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have rel := product hzero S (r ∘ A) (r ∘ B) (r ∘ V) e
    (fun i hi => by simp only [Function.comp_apply,←map_sub,←map_mul,h i hi])
  let d := digit S B (fun i => (e i:R)*V i)
  let b := ∏ i ∈ S, B i^e i
  have z : r ((∏ i ∈ S, A i^e i) - b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr eq)
  have dv : t^2 ∣ b * (t*d) := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change r (b*(t*d)) = 0
    simp only [map_sub,b,map_prod,map_pow] at z
    simp only [b,d,digit,map_mul,map_sum,map_prod,map_pow,map_natCast]
    simp only [Function.comp_apply,z,zero_mul] at rel
    exact rel.symm
  rw [mul_left_comm,sq] at dv
  exact (coprime_prod S B e hb).dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left nt).mp dv)

#print axioms expansion
#print axioms entry
#print axioms product
#print axioms extract

end
end Proofs.Beal.VariableOrbitOddExpansion
