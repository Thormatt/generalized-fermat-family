module

public import Proofs.Beal.VariableOrbitSumScore
import Mathlib.Tactic

/-! # The local Frobenius increment of a translated line -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSumFrobenius
open VariableOrbitSumScore (Digit)
open VariableOrbitSumCoefficients (det)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {G H : Type*} [CommGroup G] [CommGroup H]

def increment (φ : H →* H) (x : H) := φ x / x

theorem translated (φ : H →* H) (a t : H) (j : ℤ) :
    increment φ (a*t^j) = increment φ a * increment φ t ^ j := by
  rw [increment,increment,increment,map_mul,map_zpow,mul_div_mul_comm,div_zpow]

theorem iterate (τ : G →* G) {x d : G} (fixed : τ d=d) (eq : τ x/x=d) (h : ℕ) :
    τ^[h] x/x=d^h := by
  induction h with
  | zero => rw [Function.iterate_zero_apply,div_self',pow_zero]
  | succ h ih =>
    rw [Function.iterate_succ_apply',←div_mul_div_cancel (τ _) (τ x) x,←map_div,ih,
      map_pow,fixed,eq,pow_succ]

/-- The integer attached to the global difference is the same at every
place. The exponents on the local torsion lines can be independent. -/
theorem motion (τ : G →* G) {x d : G} {m : ℤ}
    (fixed : τ d=d) (eq : τ x/x=d^m)
    (φ : H →* H) (f : G →* H) (h : ℕ) (hf : ∀ y, φ (f y)=f (τ^[h] y))
    {a t : H} (localEq : ∃ j : ℤ, f x=a*t^j) :
    ∃ j : ℤ, (f d ^ h)^m=increment φ a * increment φ t ^ j := by
  obtain ⟨j,hj⟩ := localEq
  have h₀ : increment φ (f x)=(f d ^ h)^m := by
    rw [increment,hf,←map_div,iterate τ (by rw [map_zpow,fixed]) eq,map_pow,map_zpow]
    rw [←zpow_natCast,←zpow_mul,mul_comm,zpow_mul,zpow_natCast]
  exact ⟨j,by rw [←h₀,hj,translated]⟩

variable {q : ℕ} {I : Type*} {F : I → Type*} [∀ i, CommGroup (F i)]

def Compatible (q : ℕ) (d a t : ∀ i, F i) : Prop :=
  ∃ m : ℤ, ¬ (q:ℤ) ∣ m ∧ ∀ i, ∃ j : ℤ, d i ^ m=a i * t i ^ j

/-- A single nonzero branch motion rules out a zero offset increment at
that place, provided its torsion ambiguity has fixed image. -/
theorem single [hp : Fact q.Prime] {d a t : ∀ i, F i} {i : I}
    (tors : d i ^ q = 1) (nz : d i ≠ 1) (zero : a i=1) (fix : t i=1) :
    ¬ Compatible q d a t := by
  rintro ⟨m,hm,h⟩
  obtain ⟨j,e⟩ := h i
  rw [zero,fix,one_zpow,one_mul] at e
  obtain ⟨u,v,uv⟩ := (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr hm
  apply nz
  calc
    _ = d i ^ (u*(q:ℤ)+v*m) := by rw [uv,zpow_one]
    _ = 1 := by rw [zpow_add,mul_comm u,zpow_mul,zpow_natCast,tors,mul_comm v,zpow_mul,
      e,one_zpow,one_zpow,one_mul]

variable [Fact q.Prime]

def values (ℓ : ∀ i, Digit q (F i)) (x : ∀ i, F i) := fun i => (ℓ i).read (x i)

theorem proportional {d a t : ∀ i, F i} (h : Compatible q d a t) (ℓ : ∀ i, Digit q (F i))
    (kill : ∀ i, (ℓ i).read (t i)=0) :
    ∃ c : ZMod q, c≠0 ∧ ∀ i, values ℓ a i = c*values ℓ d i := by
  obtain ⟨m,hm,h⟩ := h
  refine ⟨m,fun e => hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp e),?_⟩
  intro i
  obtain ⟨j,e⟩ := h i
  have eq := congrArg (ℓ i).read e
  rw [(ℓ i).zpow,(ℓ i).add,(ℓ i).zpow,kill i,zero_mul,add_zero,mul_comm] at eq
  exact eq.symm

theorem mismatch {d a : I → ZMod q} (i : I) (diff : ¬(d i=0 ↔ a i=0)) :
    ¬∃ c : ZMod q, c≠0 ∧ ∀ j, a j=c*d j := by
  rintro ⟨c,hc,e⟩
  apply diff
  rw [e,mul_eq_zero,or_iff_right hc]

theorem determinant {d a : I → ZMod q} (i j : I) (nz : det d a i j ≠ 0) :
    ¬∃ c : ZMod q, c≠0 ∧ ∀ k, a k=c*d k := by
  rintro ⟨c,_,e⟩
  apply nz
  rw [det,e,e]
  ring

/-- For each fixed choice of digits, these tests with support at most
two are exhaustive, including the zero-vector cases. -/
theorem rank (d a : I → ZMod q) :
    (¬∃ c : ZMod q, c≠0 ∧ ∀ i, a i=c*d i) ↔
    (∃ i, ¬(d i=0 ↔ a i=0)) ∨ (∃ i j, det d a i j ≠ 0) := by
  constructor
  · intro bad
    by_contra! fail
    obtain ⟨agree,zero⟩ := fail
    by_cases h : ∃ i, d i ≠ 0
    · obtain ⟨i,hi⟩ := h
      exact bad ⟨a i/d i,div_ne_zero (mt (agree i).mpr hi) hi,
        VariableOrbitSumRank.collinear d a hi (zero i)⟩
    push Not at h
    exact bad ⟨1,one_ne_zero,fun i => by rw [h,one_mul];exact (agree i).mp (h i)⟩
  · rintro (⟨i,diff⟩|⟨i,j,nz⟩)
    · exact mismatch i diff
    · exact determinant i j nz

#print axioms motion
#print axioms single
#print axioms proportional
#print axioms rank

end
end Proofs.Beal.VariableOrbitSumFrobenius
