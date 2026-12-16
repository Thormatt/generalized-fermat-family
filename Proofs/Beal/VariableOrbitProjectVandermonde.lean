module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # Invertibility of the reduced interpolation equations -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectVandermonde
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
variable {K : Type*} [Field K] {g : ℕ}

/-- Evaluation of a polynomial represented by its first g coefficients. -/
theorem evaluation {α : Fin g → K} (inj : Function.Injective α) :
    Function.Bijective (fun u : Fin g → K => fun i => ∑ j, α i ^ (j:Fin g).val * u j) := by
  have unit : IsUnit (Matrix.vandermonde α) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr inj))
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit,
    Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩

private theorem square {I : Type*} [Fintype I] [DecidableEq I] (A : I → I → K)
    (inj : Function.Injective (fun u : I → K => fun j => ∑ i, A j i * u i)) :
    Function.Bijective (fun u : I → K => fun j => ∑ i, A j i * u i) :=
  ⟨inj, Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp (show Function.Injective (Matrix.of A).mulVec from inj))⟩

/-- Even powers, odd powers strictly below the principal degree, then the top power. -/
abbrev Block (g : ℕ) := Fin (g+1) ⊕ Fin g ⊕ Unit
abbrev Index (g : ℕ) := Block g × Fin g
abbrev All (g : ℕ) := Index g ⊕ Index g

def power : Block g → ℕ
  | .inl l => 2*l.val
  | .inr (.inl l) => 2*l.val+1
  | .inr (.inr _) => 2*g+1

theorem power_lt (j : Block g) : power j < 2*g+2 := by
  rcases j with l | l | u <;> simp only [power] <;> omega

def powers : Block g ≃ Fin (2*g+2) := by
  let f := fun j : Block g => (⟨power j,power_lt j⟩ : Fin (2*g+2))
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩)
  · intro i j e
    have h : power i = power j := congrArg Fin.val e
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp only [power] at h <;> simp [Fin.ext_iff] <;> omega
  simp only [Block,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  omega

@[simp] theorem powers_val (j : Block g) : (powers j).val = power j := rfl

def weighted (α H : Fin g → K) (l : ℕ) (i j : Fin g) :=
  H i^(g+1-l) * α i^j.val

def part (α H : Fin g → K) (c : K) : Block g → Fin g → Fin g → K
  | .inl l => weighted α H l.val
  | .inr (.inl l) => weighted α H l.val
  | .inr (.inr _) => fun i j => if i = j then c else 0

def entry (α H : Fin g → K) (c : K) (r s : Index g) : K :=
  if r.1 = s.1 then part α H c r.1 r.2 s.2 else 0

theorem sum_entry (α H : Fin g → K) (c : K) (u : Index g → K) (b : Block g) (i : Fin g) :
    ∑ s, entry α H c (b,i) s * u s =
      ∑ j, part α H c b i j * u (b,j) := by
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single b]
  · simp [entry]
  · intro b' _ ne
    simp [entry,Ne.symm ne]
  simp

theorem sum_weighted (α H : Fin g → K) (l : ℕ) (i : Fin g) (u : Fin g → K) :
    ∑ j, weighted α H l i j * u j =
      H i^(g+1-l) * ∑ j, α i^j.val * u j := by
  simp only [weighted,Finset.mul_sum,mul_assoc]

theorem sum_top (α H : Fin g → K) (c : K) (u : Index g → K) (i : Fin g) :
    ∑ s, entry α H c (.inr (.inr ()),i) s * u s =
      c * u (.inr (.inr ()),i) := by
  simp [sum_entry,part]

variable {α H : Fin g → K} {c : K}

theorem weighted_bijective (inj : Function.Injective α) (nz : ∀ i, H i ≠ 0) (l : ℕ) :
    Function.Bijective (fun u : Fin g → K => fun i => ∑ j, weighted α H l i j * u j) := by
  apply square
  intro u v eq
  apply (evaluation inj).1
  funext i
  have e := congrFun eq i
  simp only [sum_weighted] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (nz i)) e

theorem bijective (inj : Function.Injective α) (nz : ∀ i, H i ≠ 0) (hc : c ≠ 0) :
    Function.Bijective (fun u : Index g → K => fun r => ∑ s, entry α H c r s * u s) := by
  apply square
  intro u v eq
  have same (b : Block g) :
      (fun i => ∑ j, part α H c b i j * u (b,j)) =
        fun i => ∑ j, part α H c b i j * v (b,j) := by
    funext i
    simpa only [sum_entry] using congrFun eq (b,i)
  funext ⟨b,i⟩
  rcases b with l | l | ⟨⟩
  · exact congrFun ((weighted_bijective inj nz l.val).1 (same (.inl l))) i
  · exact congrFun ((weighted_bijective inj nz l.val).1 (same (.inr (.inl l)))) i
  · have e := congrFun eq (.inr (.inr ()),i)
    simp only [sum_top] at e
    exact mul_left_cancel₀ hc e

/-- First block for the E coefficients and second block for the interpolation rows.
Here d denotes the vector of derivative values. -/
def full (α H : Fin g → K) (c : K) (d : Fin g → K) : All g → All g → K
  | .inl r, .inl s => if r = s then d r.2 else 0
  | .inr r, .inr s => entry α H c r s
  | _, _ => 0

theorem sum_left (α H : Fin g → K) (c : K) (d : Fin g → K) (u : All g → K) (r : Index g) :
    ∑ s, full α H c d (.inl r) s * u s = d r.2 * u (.inl r) := by
  simp [Fintype.sum_sum_type,full]

theorem sum_right (α H : Fin g → K) (c : K) (d : Fin g → K) (u : All g → K) (r : Index g) :
    ∑ s, full α H c d (.inr r) s * u s =
      ∑ s, entry α H c r s * u (.inr s) := by
  simp [Fintype.sum_sum_type,full]

variable {d : Fin g → K}

theorem full_bijective (inj : Function.Injective α) (nz : ∀ i, H i ≠ 0) (hc : c ≠ 0)
    (nd : ∀ i, d i ≠ 0) :
    Function.Bijective (fun u : All g → K => fun r => ∑ s, full α H c d r s * u s) := by
  apply square
  intro u v eq
  funext r
  rcases r with r | r
  · have e := congrFun eq (.inl r)
    simp only [sum_left] at e
    exact mul_left_cancel₀ (nd r.2) e
  · have ee : (fun s => u (.inr s)) = (fun s => v (.inr s)) := by
      apply (bijective inj nz hc).1
      funext j
      simpa only [sum_right] using congrFun eq (.inr j)
    exact congrFun ee r

/-- Constant terms after moving V² and the top coefficients W to the left. -/
def offset (W : Fin g → K) : All g → K
  | .inl (b,_) => if power b = 2 then -1 else 0
  | .inr (.inr (.inr _),i) => -W i
  | .inr _ => 0

def start (c : K) (d W : Fin g → K) : All g → K
  | .inl (b,i) => if power b = 2 then (d i)⁻¹ else 0
  | .inr (.inr (.inr _),i) => W i / c
  | .inr _ => 0

theorem start_solution (α H : Fin g → K) (hc : c ≠ 0) (nd : ∀ i, d i ≠ 0)
    (W : Fin g → K) (r : All g) :
    offset W r + ∑ s, full α H c d r s * start c d W s = 0 := by
  rcases r with ⟨b,i⟩ | ⟨b,i⟩
  · rw [sum_left]
    by_cases e : power b = 2 <;> simp [offset,start,e,nd i]
  rw [sum_right,sum_entry]
  rcases b with b | b | ⟨⟩
  · simp [offset,start]
  · simp [offset,start]
  · simp [offset,start,part]
    rw [mul_comm c,div_mul_cancel₀ _ hc, neg_add_cancel]

#print axioms evaluation
#print axioms powers_val
#print axioms weighted_bijective
#print axioms bijective
#print axioms full_bijective
#print axioms start_solution

end
end Proofs.Beal.VariableOrbitProjectVandermonde
