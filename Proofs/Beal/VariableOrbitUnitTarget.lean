module

public import Proofs.Beal.VariableOrbitBranchAway
import Mathlib.Tactic

/-! # Signed cyclotomic arguments at two distinct odd primes

Requiring the three 2q-th powers to have order p excludes degenerate
atoms and keeps the condition stable under arbitrary embeddings.
All independent signs and all exponents of the q-th root are allowed.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUnitTarget
noncomputable section
set_option maxHeartbeats 750000

variable {E L : Type*} [Field E] [Field L] {p q : ℕ}

def Argument (p q : ℕ) (x : E) : Prop :=
  ∃ X Y : E, IsPrimitiveRoot (X^(2*q)) p ∧ IsPrimitiveRoot (Y^(2*q)) p ∧
    IsPrimitiveRoot ((X*Y)^(2*q)) p ∧ x=(1-X)/(1-X*Y)

theorem Argument.map {x : E} (h : Argument p q x) (i : E →+* L) :
    Argument p q (i x) := by
  obtain ⟨X,Y,hx,hy,hxy,rfl⟩ := h
  refine ⟨i X,i Y,?_,?_,?_,?_⟩
  · rw [←map_pow]; exact hx.map_of_injective i.injective
  · rw [←map_pow]; exact hy.map_of_injective i.injective
  · rw [←map_mul,←map_pow]; exact hxy.map_of_injective i.injective
  · rw [map_div₀,map_sub,map_sub,map_mul,map_one]

variable [hp : Fact p.Prime] [hq : Fact q.Prime]

omit [Fact q.Prime] in
theorem different {X : E} (h : IsPrimitiveRoot (X^(2*q)) p) : 1-X ≠ 0 := by
  apply sub_ne_zero.mpr
  rintro rfl
  exact h.ne_one hp.out.one_lt (one_pow _)

omit [Fact q.Prime] in
theorem complement {X Y : E} (h : IsPrimitiveRoot ((X*Y)^(2*q)) p) :
    1-(1-X)/(1-X*Y)=X*(1-Y)/(1-X*Y) := by
  rw [eq_div_iff (different h),sub_mul,div_mul_cancel₀ _ (different h)]
  ring

theorem Argument.terms {x : E} (h : Argument p q x) : x ≠ 0 ∧ x ≠ 1 := by
  obtain ⟨X,Y,hx,hy,hxy,rfl⟩ := h
  have nx : X ≠ 0 := fun e => hx.ne_zero hp.out.ne_zero
    (by rw [e,zero_pow (Nat.mul_ne_zero (by decide) hq.out.ne_zero)])
  refine ⟨div_ne_zero (different hx) (different hxy),Ne.symm (sub_ne_zero.mp ?_)⟩
  rw [complement hxy]
  exact div_ne_zero (mul_ne_zero nx (different hy)) (different hxy)

variable {z ξ : E} (ho : Odd p) (ne : p ≠ q)
    (hz : IsPrimitiveRoot z p) (hξ : ξ^q=1)

def atom (z ξ : E) (s i a : ℕ) : E := (-1)^s*z^i*ξ^a

theorem product (s i a t j b : ℕ) :
    atom z ξ s i a * atom z ξ t j b = atom z ξ (s+t) (i+j) (a+b) := by
  simp only [atom,pow_add]
  ac_rfl

include ho ne hz hξ in
theorem primitive (s i a : ℕ) (hi : ¬p ∣ i) :
    IsPrimitiveRoot ((atom z ξ s i a)^(2*q)) p := by
  have h : (-1:E)^(2*q)=1 := by rw [pow_mul]; simp
  have t : ξ^(2*q)=1 := by rw [mul_comm,pow_mul,hξ,one_pow]
  have cop := (Nat.coprime_primes hp.out hq.out).mpr ne
  rw [atom,mul_pow,mul_pow,pow_right_comm (-1:E),pow_right_comm ξ,
    h,t,one_pow,one_pow,one_mul,mul_one]
  exact (hz.pow_of_coprime i (hp.out.coprime_iff_not_dvd.mpr hi).symm).pow_of_coprime _
    (ho.coprime_two_left.mul_left cop.symm)

include ho ne hz hξ in
theorem argument (s i a t j b : ℕ) (hi : ¬p ∣ i) (hj : ¬p ∣ j) (hij : ¬p ∣ i+j) :
    Argument p q ((1-atom z ξ s i a)/(1-atom z ξ s i a*atom z ξ t j b)) := by
  refine ⟨_,_,primitive ho ne hz hξ s i a hi,primitive ho ne hz hξ t j b hj,?_,rfl⟩
  rw [product]
  exact primitive ho ne hz hξ _ _ _ hij

/-- The argument used in the signed boundary rows. -/
def A (z ξ : E) (i j b : ℕ) := (1-z^i*ξ)/(1+z^(i+j)*ξ^(b+1))

include ho ne hz hξ in
theorem terms (i j b : ℕ) (hi : ¬p ∣ i) (hj : ¬p ∣ j) (hij : ¬p ∣ i+j) :
    A z ξ i j b ≠ 0 ∧ A z ξ i j b ≠ 1 ∧ Argument p q (A z ξ i j b) := by
  have arg := argument ho ne hz hξ 0 i 1 1 j b hi hj hij
  have h : Argument p q (A z ξ i j b) := by
    rw [product,show 1+b=b+1 by omega] at arg
    simpa only [A,atom,pow_zero,one_mul,pow_one,zero_add,neg_mul,sub_neg_eq_add] using arg
  exact ⟨h.terms.1,h.terms.2,h⟩

#print axioms Argument.map
#print axioms Argument.terms
#print axioms argument
#print axioms terms
end
end Proofs.Beal.VariableOrbitUnitTarget
