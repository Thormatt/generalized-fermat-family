module

public import Proofs.Beal.VariableOrbitPairUnits
import Mathlib.Tactic

/-! # Product residue variance controls subgroup counts for prime inputs -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairResidue
noncomputable section

open Finset
open scoped Classical
open VariableOrbitPairUnits (count fiber weight)
open VariableOrbitPairEnergy (prod)
set_option maxHeartbeats 1400000

def hits (Q : Finset ℕ) {p : ℕ} (x : ZMod p) : ℝ :=
  (#{t ∈ Q ×ˢ Q | ((t.1 * t.2 : ℕ) : ZMod p) = x}:ℝ)

def spread (Q : Finset ℕ) (p : ℕ) : ℝ :=
  if h : p=0 then 0 else
    let _ : NeZero p := ⟨h⟩
    (p:ℝ) * ∑ x : ZMod p, (hits Q x - (Q.card:ℝ)^2/p)^2

theorem spread_eq (Q : Finset ℕ) (p : ℕ) [NeZero p] :
    spread Q p = (p:ℝ) * ∑ x : ZMod p, (hits Q x - (Q.card:ℝ)^2/p)^2 := by
  rw [spread,dite_eq_right (NeZero.ne p)]

variable {p : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ

/-- A product with nonzero residue uses two unit residues. The zero residue
is retained in the full variance. -/
theorem product (Q : Finset ℕ) (x : U) :
    prod (weight Q) x = hits Q (x:ZMod p) := by
  let A := {t ∈ Q ×ˢ Q | ((t.1*t.2:ℕ):ZMod p) = x}
  let R := (univ : Finset U).image Units.val
  have lands : (A : Set (ℕ × ℕ)).MapsTo (fun t => (t.1:ZMod p)) R := by
    intro t h
    have e := (mem_filter.mp h).2
    have nz : (t.1:ZMod p) ≠ 0 := by
      intro z
      rw [Nat.cast_mul,z,zero_mul] at e
      exact x.ne_zero e.symm
    exact mem_image.mpr ⟨Units.mk0 _ nz,mem_univ _,rfl⟩
  have atUnit (y : U) :
      {t ∈ A | ((t.1:ℕ):ZMod p) = y} = fiber Q y ×ˢ fiber Q (x/y) := by
    ext ⟨a,b⟩
    simp only [A,fiber,mem_filter,mem_product,Nat.cast_mul,
      Units.val_div_eq_div_val,eq_div_iff y.ne_zero]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,e⟩,eq⟩
      exact ⟨⟨ha,eq⟩,hb,by rw [mul_comm,←eq,e]⟩
    rintro ⟨⟨ha,eq⟩,hb,e⟩
    exact ⟨⟨⟨ha,hb⟩,by rw [eq,mul_comm,e]⟩,eq⟩
  change prod (weight Q) x = (A.card:ℝ)
  rw [card_eq_sum_card_fiberwise lands]
  unfold R
  rw [sum_image Units.val_injective.injOn,Nat.cast_sum]
  apply sum_congr rfl
  intro y _
  rw [atUnit,card_product,Nat.cast_mul]
  rfl

theorem bound (Q : Finset ℕ) (pr : ∀ n ∈ Q, n.Prime) (H : Subgroup U) :
    ((count Q H:ℝ) - ((H : Set U).toFinset.card:ℝ) *
      (((Q.erase p).card:ℝ) / ((p-1:ℕ):ℝ)))^4 ≤ spread Q p := by
  let m := (Q.card:ℝ)^2/p
  have h := VariableOrbitPairCoset.bound (weight Q) H m
  rw [VariableOrbitPairUnits.subgroup,VariableOrbitPairUnits.total Q pr,ZMod.card_units] at h
  refine h.trans ?_
  rw [spread_eq]
  refine mul_le_mul (Nat.cast_le.mpr (Nat.sub_le p 1)) ?_
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  calc
    _ = ∑ x ∈ (univ : Finset U).image Units.val, (hits Q x - m)^2 := by
      rw [sum_image Units.val_injective.injOn]
      exact sum_congr rfl fun x _ => by rw [product]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

#print axioms spread_eq
#print axioms product
#print axioms bound

end
end Proofs.Beal.VariableOrbitPairResidue
