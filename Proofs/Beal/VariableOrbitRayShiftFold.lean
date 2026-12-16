module

public import Proofs.Beal.VariableOrbitRayShiftBinomial
import Mathlib.Tactic

/-! # An exact folded-coefficient test for the axis

Under real transitivity, the shift vanishes precisely when the interior
binomial sums in all p residue classes coincide modulo q².
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftFold
open Finset VariableWitt VariableCharacter VariableCusp VariableSplitWitt
open VariableOrbitRayShiftDouble VariableOrbitRayShiftOrbit
open VariableOrbitRayShiftFourier VariableOrbitRayShiftBinomial
set_option maxHeartbeats 1100000

def row (p q j : ℕ) := ∑ i ∈ Ico 1 q, if i%p=j then q.choose i else 0
def flat (p q : ℕ) := ∀ j < p, row p q j ≡ row p q 0 [MOD q^2]

def reduced (p q j : ℕ) := ∑ i ∈ Ico 1 q, if i%p=j then entry q i else 0

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

omit hp in
theorem row_eq (j : ℕ) : row p q j=q*reduced p q j := by
  rw [row,reduced,mul_sum]
  apply sum_congr rfl
  intro i hi
  split
  · exact (entry_spec hi).symm
  · rw [mul_zero]

omit hp in
theorem reduce (i j : ℕ) :
    row p q i ≡ row p q j [MOD q^2] ↔ reduced p q i ≡ reduced p q j [MOD q] := by
  rw [row_eq,row_eq,sq,Nat.ModEq.mul_left_cancel_iff' hq.out.ne_zero]

variable {K : Type*} [Field K] [Finite K] [CharP K q] {w : K}

omit [Finite K] [CharP K q] hp hq in
theorem reduced_eq (j : ℕ) :
    (reduced p q j:K)=coeff (Ico 1 q) (fun i => (entry q i:K)) id p j := by
  simp only [reduced,coeff,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,id_eq]

variable (h : VariableAwayFields.Range p q) (odd : Odd q) (hw : IsPrimitiveRoot w p)

theorem axis_iff : ¬Shift h .axis odd hw ↔ P q w=0 := by
  have n := plus_unit h hw
  rw [map_add,map_one,residue_liftRoot] at n
  rw [Shift,not_ne_iff,axis,←plus h hw,positive,div_eq_zero_iff,
    or_iff_left (pow_ne_zero _ n),neg_eq_zero]

omit [Finite K] in
include h hw in
theorem flat_iff : flat p q ↔ ∀ u:K, IsPrimitiveRoot u p → P q u=0 := by
  have nz : (p:K)≠0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff K q,Nat.dvd_prime hp.out]
    exact not_or.mpr ⟨hq.out.ne_one,h.ne⟩
  have e := criterion (Ico 1 q) (fun i => (entry q i:K)) id hw nz
  change flat p q ↔ ∀ u:K, IsPrimitiveRoot u p →
    value (Ico 1 q) (fun i => (entry q i:K)) id u=0
  rw [e,flat]
  exact forall_congr' fun j => forall_congr' fun _ => by
    rw [←reduced_eq,←reduced_eq,reduce,CharP.cast_eq_iff_mod_eq K q]
    rfl

theorem exact_test (full : Full p q) :
    ¬Shift h .axis odd hw ↔ flat p q := by
  rw [flat_iff h hw]
  constructor
  · intro no u hu
    rw [←axis_iff h odd hu,Shift,not_ne_iff]
    exact invisible h odd hw .axis full no hu
  · intro all
    exact (axis_iff h odd hw).mpr (all w hw)

#print axioms reduce
#print axioms flat_iff
#print axioms exact_test
end Proofs.Beal.VariableOrbitRayShiftFold
