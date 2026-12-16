module

public import Proofs.Beal.VariableOrbitRankKlein
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Twelve separated labels at the two possible orderings

All twelve signed integers lie between -16 and 16. Reduction modulo
any integer greater than 32 preserves every comparison up to sign.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankLabels

open VariableOrbitRankKlein
set_option maxHeartbeats 900000

abbrev Small (x : Fin 12 → ℤ) : Prop :=
  (∀ i, x i ≠ 0 ∧ (x i).natAbs ≤ 16) ∧
  (∀ i j, x i = x j → i = j) ∧ (∀ i j, x i ≠ -x j)

theorem small : Small (labels (1:ℤ) 3 4 12) ∧ Small (labels (1:ℤ) 12 4 3) := by
  decide

theorem preserve {p : ℕ} (hp : 32 < p) {x : Fin 12 → ℤ} (h : Small x) :
    Separate (fun i => (x i : ZMod p)) := by
  have lift (a b : ℤ) (ha : a.natAbs ≤ 16) (hb : b.natAbs ≤ 16)
      (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
    have z : ((a-b : ℤ) : ZMod p) = 0 := by rw [Int.cast_sub,e,sub_self]
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
    omega
  refine ⟨fun i hi => (h.1 i).1 (lift (x i) 0 (h.1 i).2 (by decide) (by simpa using hi)),
    fun i j e => h.2.1 i j (lift _ _ (h.1 i).2 (h.1 j).2 e), ?_⟩
  intro i j e
  exact h.2.2 i j (lift (x i) (-x j) (h.1 i).2 (by simpa using (h.1 j).2)
    (by simpa using e))

theorem map_labels (p : ℕ) (a j k l : ℤ) :
    (fun i => ((labels a j k l i : ℤ) : ZMod p)) =
      labels (a : ZMod p) (j : ZMod p) (k : ZMod p) (l : ZMod p) := by
  funext i
  fin_cases i <;> simp [labels]

theorem valid {p : ℕ} (hp : 32 < p) :
    Separate (labels (1:ZMod p) 3 4 12) ∧ Separate (labels (1:ZMod p) 12 4 3) := by
  have h := And.intro (preserve hp small.1) (preserve hp small.2)
  rw [map_labels,map_labels] at h
  norm_num at h
  exact h

theorem rank {p : ℕ} (hp : 32 < p) {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (two : (2:K) ≠ 0) (r : ZMod p → V)
    (inv : ∀ x, r (-x) = -r x)
    (basis : ∀ x : Fin 12 → ZMod p, Separate x → LinearIndependent K (fun i => r (x i))) :
    LinearIndependent K (orbit r 1 3 4 12) ∧ LinearIndependent K (orbit r 1 12 4 3) :=
  ⟨of_separate two r inv basis _ _ _ _ (valid hp).1,
    of_separate two r inv basis _ _ _ _ (valid hp).2⟩

#print axioms small
#print axioms preserve
#print axioms valid
#print axioms rank

end Proofs.Beal.VariableOrbitRankLabels
