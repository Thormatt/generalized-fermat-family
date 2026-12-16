module

public import Proofs.Beal.VariableLocalMatrix
import Mathlib.Tactic

/-! # A single logarithmic derivative distinguishes proportionality of two jets -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomDigit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open PowerSeries Finset VariableLocalMatrix
open scoped PowerSeries

variable {K : Type*} [Field K] {q n : ℕ} {f g : K⟦X⟧} {a b : K}

def D (f : K⟦X⟧) := (1+X)*derivative f

theorem mul (f g : K⟦X⟧) : D (f*g) = D f * g + f * D g := by
  simp only [D, Derivation.leibniz, smul_eq_mul]
  ring

theorem sub (f g : K⟦X⟧) : D (f-g) = D f - D g := by simp [D, mul_sub]

theorem prec (h : X^(n+1) ∣ f) : X^n ∣ D f := by
  obtain ⟨g, rfl⟩ := h
  have d : D ((X:K⟦X⟧)^(n+1)) = (1+X)*(((n+1:ℕ) : K⟦X⟧)*X^n) := by
    simp [D]
  rw [mul, d, pow_succ X]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left ..) _) _)
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _)

def value : ℕ → K⟦X⟧ → K
  | 0, f => constantCoeff f
  | n+1, f => value n (D f)

theorem add_value (n : ℕ) (f g : K⟦X⟧) :
    value n (f+g) = value n f + value n g := by
  induction n generalizing f g with
  | zero => exact map_add constantCoeff f g
  | succ n ih =>
    rw [value, show D (f+g) = D f + D g by simp [D,mul_add], ih, value, value]

theorem same (h : X^(n+1) ∣ f-g) : value n f = value n g := by
  induction n generalizing f g with
  | zero => rw [pow_one] at h; exact sub_eq_zero.mp (by simpa [value] using X_dvd_iff.mp h)
  | succ n ih => exact ih (by rw [←sub]; exact prec h)

theorem zero (n : ℕ) : value n (0 : K⟦X⟧) = 0 := by
  simpa using (add_value n (0 : K⟦X⟧) 0).symm

theorem scale (n : ℕ) (u : K) (f : K⟦X⟧) : value n (C u * f) = u * value n f := by
  induction n generalizing f with
  | zero => simp [value]
  | succ n ih => rw [value,mul,show D (C u) = 0 by simp [D],zero_mul,zero_add,ih,value]

theorem sum {I : Type*} (n : ℕ) (f : I → K⟦X⟧) (s : Finset I) :
    value n (∑ i ∈ s, f i) = ∑ i ∈ s, value n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, add_value, ih]

/-- The nth Euler derivative at zero of a logarithmic derivative.
The series representing the quotient only has to work modulo X^(q−1). -/
def Digit (q n : ℕ) (f : K⟦X⟧) (a : K) : Prop :=
  constantCoeff f ≠ 0 ∧ ∃ h : K⟦X⟧,
    reduce q K (D f) = reduce q K f * reduce q K h ∧ value n h = a

theorem constant (q n : ℕ) (ha : a ≠ 0) : Digit q n (C a) 0 :=
  ⟨by simpa,0,by simp [D],zero n⟩

theorem one (q n : ℕ) : Digit q n (1 : K⟦X⟧) 0 := by
  simpa using constant q n (one_ne_zero (α:=K))

theorem Digit.mul (hf : Digit q n f a) (hg : Digit q n g b) :
    Digit q n (f*g) (a+b) := by
  obtain ⟨nf,u,hu,rfl⟩ := hf
  obtain ⟨ng,v,hv,rfl⟩ := hg
  refine ⟨by rw [map_mul]; exact mul_ne_zero nf ng,u+v,?_,add_value ..⟩
  rw [VariableOrbitRoomDigit.mul,map_add,map_mul,map_mul,hu,hv,map_mul,map_add]
  ring

theorem Digit.pow (hf : Digit q n f a) (k : ℕ) :
    Digit q n (f^k) (k*a) := by
  induction k with
  | zero => simpa using (one (K:=K) q n)
  | succ k ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul hf

theorem prod {I : Type*} (f : I → K⟦X⟧) (a : I → K) (s : Finset I)
    (h : ∀ i ∈ s, Digit q n (f i) (a i)) :
    Digit q n (∏ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (K:=K) q n)
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem unique (hn : n+3 ≤ q) (hf : Digit q n f a) (hg : Digit q n g b)
    (eq : reduce q K f = reduce q K g) : a = b := by
  obtain ⟨nf,u,hu,rfl⟩ := hf
  obtain ⟨_,v,hv,rfl⟩ := hg
  have dv : X^(q-1) ∣ f-g := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)
  have dd : X^(n+1) ∣ D f-D g := by
    rw [←sub]
    exact prec ((pow_dvd_pow _ (by omega : n+1+1 ≤ q-1)).trans dv)
  rw [←eq] at hv
  have h : X^(q-1) ∣ (D f-D g)-f*(u-v) := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    change reduce q K (D f-D g) = reduce q K (f*(u-v))
    rw [map_sub,hu,hv,map_mul,map_sub,mul_sub]
  have hp := dvd_sub dd ((pow_dvd_pow _ (by omega : n+1 ≤ q-1)).trans h)
  rw [sub_sub_cancel] at hp
  have hd := dvd_mul_of_dvd_right hp f⁻¹
  rw [←mul_assoc,PowerSeries.inv_mul_cancel _ nf,one_mul] at hd
  exact same hd

theorem separate (hn : n+3 ≤ q) (hf : Digit q n f a) (hg : Digit q n g b)
    (ne : a ≠ b) :
    scalar q (constantCoeff g) * reduce q K f ≠ scalar q (constantCoeff f) * reduce q K g := by
  intro eq
  apply ne
  have h := unique hn ((constant q n hg.1).mul hf) ((constant q n hf.1).mul hg)
    (by rw [map_mul,map_mul]; exact eq)
  simpa using h

#print axioms prod
#print axioms separate

end
end Proofs.Beal.VariableOrbitRoomDigit
