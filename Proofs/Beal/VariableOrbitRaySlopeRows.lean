module

public import Proofs.Beal.VariableOrbitRaySlopeLift
import Mathlib.Tactic.Ring

/-! # A finite certificate for the twisted projective test

One zero slope with nonzero offset, or two rows with nonzero determinant,
rule out a residue. A single nonzero slope can instead certify its unique
allowed lift. The third case only requires comparison to the digits of
0, 1 and −1. With three fixed pairs, use I = Fin 3.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySlopeRows
open VariableOrbitRaySlopeChart VariableOrbitRaySlopeLift

variable {q : ℕ} {I : Type*} (x y : I → ZMod (q^2))

def Certificate (t : ZMod q) : Prop :=
  let c := fun i => offset q (x i) (y i) t
  let s := fun i => slope q (x i) (y i) t
  (∃ i, s i = 0 ∧ c i ≠ 0) ∨
  (∃ i j, c i * s j ≠ c j * s i) ∨
  (∃ i, s i ≠ 0 ∧ ((c i = 0 ∧ (t = 0 ∨ t = 1)) ∨ (c i = s i ∧ t = -1)))

instance [Fintype I] (t : ZMod q) : Decidable (Certificate x y t) := by
  unfold Certificate
  infer_instance

variable [hq : Fact q.Prime]

private theorem last : chart q (-1) (-1) + 1 = 0 := by
  have val : (-1 : ZMod q).val = q-1 := by
    cases q with
    | zero => exact (hq.out.ne_zero rfl).elim
    | succ n => exact ZMod.val_neg_one n
  have sq0 : (q : ZMod (q^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [chart, val, Nat.cast_sub hq.out.one_le, Nat.cast_one]
  calc
    _ = (q : ZMod (q^2))^2 := by ring
    _ = 0 := sq0

private theorem check {c s : I → ZMod q} {t k : ZMod q}
    (test : (∃ i, s i = 0 ∧ c i ≠ 0) ∨
      (∃ i j, c i * s j ≠ c j * s i) ∨
      (∃ i, s i ≠ 0 ∧ ((c i = 0 ∧ (t = 0 ∨ t = 1)) ∨ (c i = s i ∧ t = -1))))
    (eq : ∀ i, c i + s i*k = 0) :
    chart q t k = 0 ∨ chart q t k = 1 ∨ chart q t k + 1 = 0 := by
  rcases test with ⟨i,h,n⟩ | ⟨i,j,n⟩ | ⟨i,h,v⟩
  · exact (n (by simpa only [h,zero_mul,add_zero] using eq i)).elim
  · apply (n _).elim
    rw [eq_neg_of_add_eq_zero_left (eq i), eq_neg_of_add_eq_zero_left (eq j)]
    ring
  rcases v with ⟨v,e⟩ | ⟨v,rfl⟩
  · have hk : k = 0 := (mul_eq_zero.mp (by simpa only [v,zero_add] using eq i)).resolve_left h
    rcases e with rfl | rfl
    · left
      simp only [chart,hk,ZMod.val_zero,Nat.cast_zero,mul_zero,add_zero]
    · right; left
      rw [chart,hk,ZMod.val_zero,Nat.cast_zero,mul_zero,add_zero,
        ZMod.val_one'' hq.out.ne_one,Nat.cast_one]
  · have hk : k = -1 := by
      apply mul_left_cancel₀ h
      rw [mul_neg_one]
      simpa only [v] using eq_neg_of_add_eq_zero_right (eq i)
    right; right
    rw [hk,last]

theorem apply (tests : ∀ t : ZMod q, Certificate x y t) {a b : ZMod (q^2)}
    (hp : IsUnit a ∨ IsUnit b) (rows : ∀ i, Row q (x i) (y i) a b) : Axis q a b := by
  apply good a b hp
  intro z chart_rows
  have e := fun i => chart_rows (x i) (y i) (rows i)
  rw [VariableOrbitRaySlopeLift.split z] at e ⊢
  exact check (c := fun i => offset q (x i) (y i) (red q z))
    (s := fun i => slope q (x i) (y i) (red q z)) (tests (red q z))
    (fun i => (linear _ _ _ _).mp (e i))

theorem natural (tests : ∀ n : ℕ, n < q → Certificate x y (n : ZMod q))
    {a b : ZMod (q^2)} (hp : IsUnit a ∨ IsUnit b)
    (rows : ∀ i, Row q (x i) (y i) a b) : Axis q a b := by
  exact apply x y (fun t => by simpa only [ZMod.natCast_zmod_val] using tests t.val t.val_lt)
    hp rows

end Proofs.Beal.VariableOrbitRaySlopeRows

#print axioms Proofs.Beal.VariableOrbitRaySlopeRows.apply
#print axioms Proofs.Beal.VariableOrbitRaySlopeRows.natural
