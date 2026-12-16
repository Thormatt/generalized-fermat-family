module

public import Proofs.Beal.VariableOrbitRayAuxVirtualDual
import Mathlib.Tactic

/-! # Norm symbols at arbitrary residue degrees for the real branches -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxLower
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset NumberField VariableUnits VariableRealFactor
open VariableOrbitRayAuxRepresentatives (Rep integral)
variable {p q ℓ : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [hℓ : Fact ℓ.Prime]
    {L : Type*} [Field L] {D : Type*} [CommMonoid D]
    {I J : Type*} [Fintype I]

def point (ι : ZMod ℓ →+* L) (x : Option (ZMod ℓ)) (d : L) : L :=
  match x with
  | none => d
  | some t => 1-d*ι t

def Y (ι : ZMod ℓ →+* L) (k : Bool) (x : Option (ZMod ℓ)) (d : L) : L :=
  point ι x d / (if k then d else 1)

/-- Necessary condition for the slope to come from a rational pair.
It is also valid in characteristic two. -/
def Allowed : Option (ZMod ℓ) → Prop
  | none => True
  | some t => ∃ s : ZMod ℓ, s^2 = 1 - 4*t

theorem allowed {A B : ZMod ℓ} (h : A+B ≠ 0) :
    Allowed (some (A*B/(A+B)^2)) := by
  refine ⟨(A-B)/(A+B),?_⟩
  field_simp
  ring

/-- A single projective slope in the prime field works at all the chosen places. -/
theorem normalize (ι : ZMod ℓ →+* L) {a b : ℤ} (hab : IsCoprime a b) :
    ∃ (x : Option (ZMod ℓ)) (s : L), s ≠ 0 ∧ Allowed x ∧
      ∀ d : L, ((a:L)+b)^2 - d * ((a:L)*b) = s * point ι x d := by
  have inj := ι.injective
  by_cases h : (a:ZMod ℓ)+b = 0
  · have n := VariableOrbitRayAuxNormalize.infinite hab h
    have z : (a:L)+b = 0 := by simpa using congrArg ι h
    have v : (a:L)*b ≠ 0 := by
      simpa using (map_ne_zero_iff ι inj).mpr n
    refine ⟨none,-((a:L)*b),neg_ne_zero.mpr v,trivial,fun d => ?_⟩
    rw [point,z]
    ring
  have n : (a:L)+b ≠ 0 := by simpa using (map_ne_zero_iff ι inj).mpr h
  refine ⟨some (((a:ZMod ℓ)*b)/((a:ZMod ℓ)+b)^2),((a:L)+b)^2,
    pow_ne_zero _ n,allowed h,fun d => ?_⟩
  rw [point,map_div₀,map_pow,map_add,map_mul,map_intCast,map_intCast]
  field_simp

/-- Quotient the observed product of symbols by an unknown common scalar.
The places may be incomplete and each zero of the numerator is erased. -/
def Match (ι : ZMod ℓ →+* L) (σ : L →* D) (d : J → L) (w : I → J → D)
    (k : Bool) (e : I → ZMod q) : Prop :=
  ∃ (x : Option (ZMod ℓ)) (c : D), Allowed x ∧ ∀ j, Y ι k x (d j) ≠ 0 →
    σ (Y ι k x (d j)) * ∏ i, w i j ^ (e i).val = c

variable {K : Type*} [Field K] [NumberField K] {z : K} (hz : IsPrimitiveRoot z p)
    {T : I → O K} {u : O K} {a b : ℤ} {e : I → ZMod q} {k : Bool}

/-- The symbol can be a norm followed by a power residue map. The constant
is allowed to depend on this prime and on the solution, but not on j. -/
theorem localize (ι : ZMod ℓ →+* L) (σ : L →* D)
    (kill : ∀ y : L, y ≠ 0 → σ (y^q) = 1) (np : (p:L) ≠ 0)
    (d : J → L) (nd : ∀ j, d j ≠ 0) (w : I → J → D)
    (tables : ∀ j, ∃ φ : O K →+* L, φ (delta hz) = d j ∧
      ∀ i, φ (T i) ≠ 0 ∧ σ (φ (T i)) = w i j)
    (rep : Rep T u e) (hab : IsCoprime a b) (n : ℕ)
    (eq : (p:O K)^n * quadratic hz a b = (if k then delta hz else 1)*u) :
    Match ι σ d w k e := by
  obtain ⟨x,s,hs,ok,proj⟩ := normalize ι hab
  obtain ⟨y,hy⟩ := integral rep
  let t := (p:L)^n*s
  have nt : t ≠ 0 := mul_ne_zero (pow_ne_zero n np) hs
  refine ⟨x,σ t⁻¹,ok,fun j hv => ?_⟩
  obtain ⟨φ,hφ,ht⟩ := tables j
  have hn : (if k then d j else 1) ≠ 0 := by split <;> simp [nd j]
  have he := congrArg φ eq
  rw [quadratic] at he
  simp only [map_mul,map_pow,map_natCast,map_sub,map_add,map_intCast,apply_ite φ,
    map_one,hφ] at he
  rw [proj _,←mul_assoc] at he
  have ee : t * Y ι k x (d j) = φ u := by
    rw [Y,←mul_div_assoc,show t * point ι x (d j) = _ from he,mul_div_cancel_left₀ _ hn]
  have hr := congrArg φ hy
  simp only [map_mul,map_prod,map_pow] at hr
  rw [←ee,mul_assoc] at hr
  have ny : φ y ≠ 0 := by
    intro h
    rw [h,zero_pow hq.out.ne_zero] at hr
    exact mul_ne_zero nt (mul_ne_zero hv (prod_ne_zero_iff.mpr
      fun i _ => pow_ne_zero _ (ht i).1)) hr
  have read : Y ι k x (d j) * ∏ i, φ (T i) ^ (e i).val = t⁻¹ * (φ y)^q := by
    rw [←hr,inv_mul_cancel_left₀ nt]
  have r := congrArg σ read
  rw [map_mul,map_prod,map_mul,kill _ ny,mul_one] at r
  simpa only [map_pow,fun i => (ht i).2] using r

#print axioms allowed
#print axioms normalize
#print axioms localize

end
end Proofs.Beal.VariableOrbitRayAuxLower
