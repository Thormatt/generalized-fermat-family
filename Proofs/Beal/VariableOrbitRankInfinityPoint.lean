module

public import Proofs.Beal.VariableOrbitRankProduct
import Mathlib.Tactic

/-! # A common curve and reference from a cross ratio and a pair of powers -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityPoint
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankProduct (δ Y Z)
open VariableOrbitRankCross (cross)
variable {K : Type*} [Field K] {g q : ℕ}
set_option maxHeartbeats 1800000

def scale (C : K) := -(2*C-1)^2 / (C*(1-C))
def beta (g : ℕ) (C : K) := scale C ^ (g+1) / (2*(2*C-1))
def ref (g : ℕ) (C : K) := scale C ^ (g+1) / 2
def ratio (C U W : K) := C*U/W
def ordinate (g : ℕ) (C U W : K) := beta g C * (2*ratio C U W-1)

variable {C U V W v : K}
theorem nz (two : (2:K)≠0) (a : C≠0) (b : 1-C≠0) (t : 2*C-1≠0) (g : ℕ) :
    scale C ≠ 0 ∧ beta g C ≠ 0 ∧ ref g C ≠ 0 := by
  have d : scale C≠0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ t)) (mul_ne_zero a b)
  exact ⟨d,div_ne_zero (pow_ne_zero _ d) (mul_ne_zero two t),div_ne_zero (pow_ne_zero _ d) two⟩

theorem shape (hg : 2*g+1=q) (two : (2:K)≠0)
    (a : C≠0) (b : 1-C≠0) (t : 2*C-1≠0) :
    scale C ^ q = -(4 * (beta g C)^2) * (C*(1-C)) := by
  have e : (scale C^(g+1))^2 = scale C^q * scale C := by
    rw [←pow_mul,show (g+1)*2=q+1 by omega,pow_succ]
  have s : scale C * (C*(1-C)) = -(2*C-1)^2 := div_mul_cancel₀ _ (mul_ne_zero a b)
  rw [beta,div_pow,e]
  field_simp
  linear_combination 4 * scale C ^ q * s

theorem general (hg : 2*g+1=q) (two : (2:K)≠0)
    (a : C≠0) (b : 1-C≠0) (t : 2*C-1≠0)
    (u : K) (rel : u*(1-u)=C*(1-C)*v^q) :
    (beta g C*(2*u-1))^2-(beta g C)^2=(scale C*v)^q := by
  rw [mul_pow (scale C),shape hg two a b t]
  linear_combination -4*(beta g C)^2*rel

theorem reference (hg : 2*g+1=q) (two : (2:K)≠0)
    (a : C≠0) (b : 1-C≠0) (t : 2*C-1≠0) :
    ref g C = beta g C*(2*C-1) ∧ (ref g C)^2-(beta g C)^2=(scale C)^q := by
  have e : ref g C = beta g C*(2*C-1) := by rw [ref,beta];field_simp
  refine ⟨e,?_⟩
  rw [e]
  simpa only [mul_one] using general (v:=1) hg two a b t C (by rw [one_pow,mul_one])

theorem point (hg : 2*g+1=q) (two : (2:K)≠0)
    (a : C≠0) (b : 1-C≠0) (t : 2*C-1≠0)
    (linear : W=C*U+(1-C)*V) (wz : W≠0) (pow : v^q=U*V/W^2) :
    (ordinate g C U W)^2-(beta g C)^2=(scale C*v)^q := by
  apply general hg two a b t
  rw [pow]
  exact VariableOrbitRankCross.quotient C U V W linear wz

#print axioms reference
#print axioms point

end
end Proofs.Beal.VariableOrbitRankInfinityPoint
