module

public import Proofs.Beal.VariableOrbitRayShiftOrbit
import Mathlib.Tactic

/-! # Fourier projection onto a folded coefficient

A polynomial vanishes on all primitive p-th roots if and only if
its p folded coefficients coincide. A primitive root in the field
and p nonzero there suffice.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftFourier
open Finset
noncomputable section
set_option maxHeartbeats 1400000

variable {K : Type*} [Field K] {p : ℕ} {w : K}

def project (w : K) (p j : ℕ) (f : K → K) :=
  ∑ k ∈ range p, f (w^k) / ((w^j)^k)

theorem vanishing [hp : Fact p.Prime] (hw : IsPrimitiveRoot w p)
    (f : K → K) (zero : ∀ u : K, IsPrimitiveRoot u p → f u=0) (j : ℕ) :
    project w p j f=f 1 := by
  rw [project,sum_eq_single_of_mem 0 (mem_range.mpr hp.out.pos),pow_zero,pow_zero,div_one]
  intro i hi nz
  have cop : i.Coprime p := (hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero nz) (mem_range.mp hi))).symm
  rw [zero _ (hw.pow_of_coprime i cop),zero_div]

theorem monomial (hw : IsPrimitiveRoot w p) (hp : 0<p) {j : ℕ} (lt : j<p)
    (a : K) (m : ℕ) :
    project w p j (fun x => a*x^m) = (p:K)*(if m%p=j then a else 0) := by
  have nz := pow_ne_zero j (hw.ne_zero hp.ne')
  have e (k : ℕ) : a*(w^k)^m/(w^j)^k = a*(w^m/w^j)^k := by
    rw [div_pow,←pow_mul,mul_comm k m,pow_mul,mul_div_assoc]
  unfold project
  simp only [e,←mul_sum]
  split
  next h =>
    rw [pow_eq_pow_mod m hw.pow_eq_one,h,div_self nz]
    simp only [one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,mul_comm]
  next h =>
    have ne : w^m/w^j ≠ 1 := by
      rw [ne_eq,div_eq_one_iff_eq nz,pow_eq_pow_mod m hw.pow_eq_one]
      exact fun eq => h (hw.pow_inj (Nat.mod_lt _ hp) lt eq)
    have z := geom_sum_mul (w^m/w^j) p
    rw [div_pow,←pow_mul,mul_comm m p,pow_mul,hw.pow_eq_one,one_pow,←pow_mul,
      mul_comm j p,pow_mul,hw.pow_eq_one,one_pow,div_one,sub_self] at z
    rw [(mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ne),mul_zero,mul_zero]

variable {ι : Type*} (s : Finset ι) (a : ι → K) (e : ι → ℕ)

def value (x : K) := ∑ i ∈ s, a i * x^(e i)
def coeff (p j : ℕ) := ∑ i ∈ s, if e i % p = j then a i else 0

theorem project_value (hw : IsPrimitiveRoot w p) (hp : 0<p) {j : ℕ} (lt : j<p) :
    project w p j (value s a e)=(p:K)*coeff s a e p j := by
  unfold project value coeff
  simp only [sum_div]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl (fun i _ => monomial hw hp lt (a i) (e i))

theorem fold (hp : 0<p) (root : w^p=1) :
    value s a e w=∑ j ∈ range p, coeff s a e p j*w^j := by
  unfold value coeff
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq_of_mem _ _ _ (mem_range.mpr (Nat.mod_lt _ hp)),
    ←pow_eq_pow_mod _ root]

theorem criterion [hp : Fact p.Prime] (hw : IsPrimitiveRoot w p) (nz : (p:K)≠0) :
    (∀ u : K, IsPrimitiveRoot u p → value s a e u=0) ↔
      ∀ j < p, coeff s a e p j=coeff s a e p 0 := by
  constructor
  · intro z j lt
    apply mul_left_cancel₀ nz
    rw [←project_value s a e hw hp.out.pos lt,
      ←project_value s a e hw hp.out.pos hp.out.pos,vanishing hw _ z,vanishing hw _ z]
  · intro eq u hu
    rw [fold s a e hp.out.pos hu.pow_eq_one]
    calc
      _ = ∑ j ∈ range p, coeff s a e p 0*u^j := sum_congr rfl
        (fun j hj => by rw [eq j (mem_range.mp hj)])
      _ = 0 := by rw [←mul_sum,hu.geom_sum_eq_zero hp.out.one_lt,mul_zero]

#print axioms vanishing
#print axioms monomial
#print axioms project_value
#print axioms criterion
end
end Proofs.Beal.VariableOrbitRayShiftFourier
