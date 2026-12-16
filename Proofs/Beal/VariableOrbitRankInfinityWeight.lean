module

public import Proofs.Beal.VariableOrbitRankInfinityFunctional
import Mathlib.Tactic

/-! # A surviving coefficient of the two cross-ratio combinations -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityWeight
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 7400

/-- The two quotients for C and 1−C in either ordering. -/
def weight {G : Type*} [AddCommGroup G] (o : Bool) (f : ℕ → G) : G :=
  let a := (f 16+f 8)+(f 4+f 2)
  let b := (f 7+f 1)+(f 13+f 11)
  let c := (f 15+f 9)+(f 5+f 3)
  if o then (b-a)+(c-a) else (a-b)+(c-b)

theorem map_weight {G H : Type*} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H)
    (o : Bool) (f : ℕ → G) :
    φ (weight o f) = weight o (fun n => φ (f n)) := by
  cases o <;> simp only [weight,Bool.false_eq_true,↓reduceIte,map_add,map_sub]

theorem evaluate {K : Type*} [Field K] (o : Bool) (f : ℕ → K) {x y : K}
    (hit : f 1=y-x) (miss : ∀ n, 1<n → n≤16 → f n=y) :
    weight o f = if o then -x else 2*x := by
  have e (i : ℕ) (h : 1 < i ∧ i≤16) := miss i h.1 h.2
  cases o <;> simp only [weight,Bool.false_eq_true,↓reduceIte,hit,
    e 16 (by decide),e 8 (by decide),e 4 (by decide),e 2 (by decide),
    e 7 (by decide),e 13 (by decide),e 11 (by decide),e 15 (by decide),
    e 9 (by decide),e 5 (by decide),e 3 (by decide)] <;> ring

open VariableOrbitRankInfinityFunctional (cut atom annihilate)
open VariableFoldedMatrix
open VariableOrbitRayShiftDouble (d)
open VariableOrbitRayUnitFold (vector)
open VariableOrbitRayUnitDual (Dual)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharP K q] [Finite K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "ι" => ZMod.castHom (dvd_refl q) K

def digit (q : ℕ) [Fact q.Prime] [CharP K q] (o : Bool) (z : K) :=
  weight o (fun n => d q (z^n))

variable (hw : IsPrimitiveRoot w p) {D : DigitData p q}
    {L : ZMod p → ZMod q} {c : ZMod q} (dual : Dual (vector D) L c)
include hw dual

theorem detect (big : 32<p) (o : Bool) :
    cut L w (digit q o) = if o then -(p:K) else 2*(p:K) := by
  have as_weight : (digit q o : K → K) = weight o (fun n z => d q (z^n)) := by
    cases o <;> rfl
  rw [as_weight,map_weight]
  apply evaluate (y:=(p:K)*ι c)
  · rw [atom hw dual (by simp : ((1:ℕ):P)≠0),ite_eq_left (Or.inl Nat.cast_one),map_sub,map_one]
    ring
  · intro n lt le
    have nz : (n:P)≠0 := (ZMod.natCast_eq_zero_iff _ p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have miss : ¬ ((n:P)=1 ∨ (n:P)= -1) := by
      rintro (eq|eq)
      · have e := congrArg ZMod.val eq
        rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_one] at e
        omega
      · have bad : p ∣ n+1 := (ZMod.natCast_eq_zero_iff _ _).mp
          (by rw [Nat.cast_add,Nat.cast_one,eq,neg_add_cancel])
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) bad
    rw [atom hw dual nz,ite_eq_right miss,zero_sub,map_neg,mul_neg,neg_neg]

theorem live (ne : p≠q) (odd : Odd q) (big : 32<p) (o : Bool) :
    ¬ ∀ z : K, IsPrimitiveRoot z p → digit q o z=0 := by
  intro e
  have nz := (CharP.cast_eq_zero_iff K q p).not.mpr
    (hq.out.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq.out hp.out).mpr ne.symm))
  have two : (2:K)≠0 := by
    obtain ⟨g,hg⟩ := odd
    exact VariableCusp.residue_two_ne hg.symm
  have van := annihilate hw dual _ e
  rw [detect hw dual big] at van
  split at van
  · exact neg_ne_zero.mpr nz van
  · exact mul_ne_zero two nz van

#print axioms detect
#print axioms live

end
end Proofs.Beal.VariableOrbitRankInfinityWeight
