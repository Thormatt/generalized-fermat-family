module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # Rational reduction with an explicit denominator prime to q -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliIntegral

/-- An integral representative at q and its residue. -/
def Red (q : ℕ) (x : ℚ) (y : ZMod q) : Prop :=
  ∃ a b : ℤ, (b : ZMod q) ≠ 0 ∧ x * (b : ℚ) = a ∧ y * (b : ZMod q) = a

namespace Red
variable {q : ℕ} [Fact q.Prime] {x u : ℚ} {y v : ZMod q}

theorem intCast (a : ℤ) : Red q a a := ⟨a, 1, by simp⟩

theorem natCast (a : ℕ) : Red q a a := by
  simpa using (intCast (q := q) (a : ℤ))

theorem zero : Red q 0 0 := by simpa using (natCast (q := q) 0)

theorem one : Red q 1 1 := by simpa using (natCast (q := q) 1)

theorem neg (h : Red q x y) : Red q (-x) (-y) := by
  obtain ⟨a,b,hb,ex,ey⟩ := h
  exact ⟨-a,b,hb,by rw [neg_mul,ex,Int.cast_neg],by rw [neg_mul,ey,Int.cast_neg]⟩

theorem add (h : Red q x y) (k : Red q u v) : Red q (x+u) (y+v) := by
  obtain ⟨a,b,hb,ex,ey⟩ := h
  obtain ⟨c,d,hd,eu,ev⟩ := k
  refine ⟨a*d+c*b,b*d,by rw [Int.cast_mul]; exact mul_ne_zero hb hd,?_,?_⟩ <;>
    push_cast <;> rw [add_mul,← mul_assoc, ← mul_assoc]
  · rw [mul_right_comm u,ex,eu]
  · rw [mul_right_comm v,ey,ev]

theorem sub (h : Red q x y) (k : Red q u v) : Red q (x-u) (y-v) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Red q x y) (k : Red q u v) : Red q (x*u) (y*v) := by
  obtain ⟨a,b,hb,ex,ey⟩ := h
  obtain ⟨c,d,hd,eu,ev⟩ := k
  refine ⟨a*c,b*d,by rw [Int.cast_mul]; exact mul_ne_zero hb hd,?_,?_⟩ <;>
    rw [Int.cast_mul,Int.cast_mul,mul_mul_mul_comm]
  · rw [ex,eu]
  · rw [ey,ev]

theorem pow (h : Red q x y) (n : ℕ) : Red q (x^n) (y^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one (q := q))
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem inv (h : Red q x y) (hy : y ≠ 0) : Red q x⁻¹ y⁻¹ := by
  obtain ⟨a,b,hb,ex,ey⟩ := h
  have ha : (a:ZMod q) ≠ 0 := ey ▸ mul_ne_zero hy hb
  have ha' : (a:ℚ) ≠ 0 := by
    exact_mod_cast (show a ≠ 0 from fun e => ha (by rw [e,Int.cast_zero]))
  have hx : x ≠ 0 := fun e => ha' (by rw [←ex,e,zero_mul])
  exact ⟨b,a,ha,by rw [←ex,inv_mul_cancel_left₀ hx],by rw [←ey,inv_mul_cancel_left₀ hy]⟩

theorem div (h : Red q x y) (k : Red q u v) (hv : v ≠ 0) : Red q (x/u) (y/v) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (k.inv hv)

theorem frac (a b : ℕ) (hb : (b:ZMod q) ≠ 0) : Red q ((a:ℚ)/b) ((a:ZMod q)/b) :=
  (natCast a).div (natCast b) hb

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℚ} {g : ι → ZMod q}
    (h : ∀ i ∈ s, Red q (f i) (g i)) : Red q (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (q := q))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem unique (h : Red q x y) (k : Red q x v) : y = v := by
  obtain ⟨a,b,hb,ex,ey⟩ := h
  obtain ⟨c,d,hd,eu,ev⟩ := k
  have e : (a:ℚ)*d = (c:ℚ)*b := by rw [←ex,←eu,mul_right_comm]
  have ee : a*d = c*b := by exact_mod_cast e
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  rw [←mul_assoc,ey,mul_comm (b:ZMod q) d,←mul_assoc,ev]
  rw [←Int.cast_mul,←Int.cast_mul,ee]

#print axioms div
#print axioms sum
#print axioms unique

end Red
end Proofs.Beal.VariableOrbitBernoulliIntegral
