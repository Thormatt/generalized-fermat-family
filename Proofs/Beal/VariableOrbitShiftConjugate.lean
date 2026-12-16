module

public import Proofs.Beal.VariableOrbitShiftGraph
public import Proofs.Beal.VariableAwayFields
import Mathlib.Tactic

/-! # Conjugate axes as a quadratic graph over the fixed field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableCover VariableMumford VariableLocalization
open VariableAwayFields (Range k j mem_fixed)
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E] (h : Range p q)
local notation "F" => k E h
local notation "τ₀" => j E h
local notation "ι" => algebraMap F E

theorem involutive : Function.Involutive τ₀ := by
  intro a
  change (VariableAwayFields.sigma E h * VariableAwayFields.sigma E h) a = a
  rw [←sq,←VariableAwayFields.order_sigma E h,pow_orderOf_eq_one,AlgEquiv.one_apply]

def trace (x : E) : F :=
  ⟨x+τ₀ x,(mem_fixed E h _).mpr (by rw [map_add,involutive E h x,add_comm])⟩

def product (x : E) : F :=
  ⟨x*τ₀ x,(mem_fixed E h _).mpr (by rw [map_mul,involutive E h x,mul_comm])⟩

def slope (x y : E) : F :=
  ⟨(y-τ₀ y)/(x-τ₀ x),(mem_fixed E h _).mpr (by
    rw [map_div₀,map_sub,map_sub,involutive E h y,involutive E h x]
    rw [←neg_sub y,←neg_sub x,neg_div_neg_eq])⟩

def intercept (x y : E) : F :=
  ⟨(x*τ₀ y-τ₀ x*y)/(x-τ₀ x),(mem_fixed E h _).mpr (by
    rw [map_div₀,map_sub,map_mul,map_mul,map_sub,involutive E h y,involutive E h x]
    rw [←neg_sub (x*τ₀ y),←neg_sub x,neg_div_neg_eq])⟩

def u (x : E) : F[X] := X^2-C (trace E h x)*X+C (product E h x)
def v (x y : E) : F[X] := C (slope E h x y)*X+C (intercept E h x y)

variable (d : k E h) [IsDedekindDomain (Cover q d)] (x y : E)

/-- The point sum over the fixed field, defined before passing to local maps. -/
def pair : ClassGroup (Cover q d) :=
  ClassGroup.mk0 (graphIdeal q d (u E h x) (v E h x y))

theorem fixed (σ : F →+* F) (sd : σ d=d) (τ : E →+* E)
    (comm : ∀ r : F, τ (ι r)=ι (σ r))
    (sx : τ x=x) (sy : τ y=y) (sjx : τ (τ₀ x)=τ₀ x) (sjy : τ (τ₀ y)=τ₀ y) :
    classMap q σ sd (pair E h d x y)=pair E h d x y := by
  have tr : σ (trace E h x) = trace E h x := by
    apply (ι).injective
    rw [←comm]
    change τ (x+τ₀ x)=x+τ₀ x
    rw [map_add,sx,sjx]
  have pr : σ (product E h x) = product E h x := by
    apply (ι).injective
    rw [←comm]
    change τ (x*τ₀ x)=x*τ₀ x
    rw [map_mul,sx,sjx]
  have sl : σ (slope E h x y) = slope E h x y := by
    apply (ι).injective
    rw [←comm]
    change τ ((y-τ₀ y)/(x-τ₀ x))=(y-τ₀ y)/(x-τ₀ x)
    rw [map_div₀,map_sub,map_sub,sy,sjy,sx,sjx]
  have inc : σ (intercept E h x y) = intercept E h x y := by
    apply (ι).injective
    rw [←comm]
    change τ ((x*τ₀ y-τ₀ x*y)/(x-τ₀ x))=(x*τ₀ y-τ₀ x*y)/(x-τ₀ x)
    rw [map_div₀,map_sub,map_mul,map_mul,map_sub,sy,sjy,sx,sjx]
  rw [pair,VariableOrbitShiftGraph.mapped]
  simp only [u,v,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    map_X,map_C,tr,pr,sl,inc]

#print axioms involutive
#print axioms pair
#print axioms fixed

end
end Proofs.Beal.VariableOrbitShiftConjugate
