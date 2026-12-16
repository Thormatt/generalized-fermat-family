module

public import Proofs.Beal.VariableDiagonalSieve
public import Proofs.Beal.VariableRamifiedSieve
import Mathlib.Tactic

/-! # A two-trace sieve for the unramified equal slope

For traces s,t let d = 2−s, e = 2−t, A = d(4−e) and B = e(4−d).
Eliminating ab between the two specialized quadratic identities gives

    A y^q − B x^q = (d−e) (a+b)^2.

When the sum is a nonzero q-th power, test the two normalized powers.
At sum zero, x cannot vanish by coprimality and we test the ratio y/x.
The candidates are zero and the roots of unity of order dividing
h = (ℓ−1)/q. This gives a small check even when q is large.
-/

@[expose] public section
namespace Proofs.Beal.VariableDiagonalChecks
open NumberField VariableRealFactor VariableDiagonalSieve
open VariableRamifiedSieve (coeffs place)
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {p q ℓ h : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [hl : Fact ℓ.Prime]

/-- The final index accounts for zero. -/
def candidate (g : ZMod ℓ) (i : Fin (h+1)) : ZMod ℓ :=
  if i.val < h then g^i.val else 0

/-- Finite certificate. The two traces may be taken at either sign of ℓ modulo p. -/
abbrev Checks (p q ℓ : ℕ) [Fact ℓ.Prime] (s t g : ZMod ℓ) : Prop :=
  let h := (ℓ-1)/q
  let d := 2-s
  let e := 2-t
  let A := d*(4-e)
  let B := e*(4-d)
  (p : ZMod ℓ) ≠ 0 ∧ (p ∣ ℓ-1 ∨ p ∣ ℓ+1) ∧
    s ≠ 2 ∧ coeffs s p = (1,0) ∧ t ≠ 2 ∧ coeffs t p = (1,0) ∧
    0 < h ∧ q*h = ℓ-1 ∧ g^h = 1 ∧ (∀ i : Fin h, 0 < i.val → g^i.val ≠ 1) ∧
    (∀ i : Fin (h+1), A*candidate g i ≠ B) ∧
    (∀ i j : Fin (h+1), A*candidate g j - B*candidate g i ≠ d-e)

private theorem covered [NeZero h] {g : ZMod ℓ} (hg : IsPrimitiveRoot g h) (hh : q*h = ℓ-1)
    (r : ZMod ℓ) : ∃ i : Fin (h+1), candidate g i = r^q := by
  by_cases z : r^q = 0
  · exact ⟨⟨h,Nat.lt_succ_self h⟩, by simp [candidate,z]⟩
  have eq : (r^q)^h = 1 := by
    rw [← pow_mul,hh]
    apply ZMod.pow_card_sub_one_eq_one
    intro hr
    rw [hr,zero_pow hq.out.ne_zero] at z
    exact z rfl
  obtain ⟨i,hi,he⟩ := hg.eq_pow_of_pow_eq_one eq
  exact ⟨⟨i,by omega⟩, by simpa [candidate,hi] using he⟩

omit hp in
private theorem impossible {s t g : ZMod ℓ} (ok : Checks p q ℓ s t g)
    {a b u x y : ZMod ℓ} (hab : IsCoprime a b) (hs : a+b = u^q)
    (hx : (a+b)^2-(2-s)*(a*b) = (4-(2-s))*x^q)
    (hy : (a+b)^2-(2-t)*(a*b) = (4-(2-t))*y^q) : False := by
  obtain ⟨_,_,ns,_,_,_,pos,hh,one,order,infty,finite⟩ := ok
  let h := (ℓ-1)/q
  let d := 2-s
  let e := 2-t
  let A := d*(4-e)
  let B := e*(4-d)
  let : NeZero h := ⟨pos.ne'⟩
  have hg : IsPrimitiveRoot g h :=
    IsPrimitiveRoot.mk_of_lt g pos one (fun i hi lt => order ⟨i,lt⟩ hi)
  have eq : A*y^q - B*x^q = (d-e)*(a+b)^2 := by
    dsimp [A,B,d,e]
    linear_combination (2-t)*hx - (2-s)*hy
  by_cases zero : a+b = 0
  · have nab : a*b ≠ 0 := by
      intro h
      rcases mul_eq_zero.mp h with ha | hb
      · simp [ha] at zero
        exact hab.ne_zero_or_ne_zero.elim (· ha) (· zero)
      · simp [hb] at zero
        exact hab.ne_zero_or_ne_zero.elim (· zero) (· hb)
    have nx : x ≠ 0 := by
      intro z
      rw [zero,zero_pow (by decide : 2 ≠ 0),z,zero_pow hq.out.ne_zero,mul_zero,
        zero_sub,neg_eq_zero] at hx
      exact mul_ne_zero (sub_ne_zero.mpr ns.symm) nab hx
    rw [zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_eq_zero] at eq
    obtain ⟨i,hi⟩ := covered hg hh (y/x)
    apply infty i
    change A*candidate g i = B
    rw [hi,div_pow,← mul_div_assoc,div_eq_iff (pow_ne_zero q nx),eq]
  · have nu : u ≠ 0 := by
      intro z
      exact zero (by rw [hs,z,zero_pow hq.out.ne_zero])
    have scale : (a+b)^2 = (u^2)^q := by
      rw [hs,← pow_mul,← pow_mul,Nat.mul_comm q]
    obtain ⟨i,hi⟩ := covered hg hh (x/u^2)
    obtain ⟨j,hj⟩ := covered hg hh (y/u^2)
    apply finite i j
    change A*candidate g j - B*candidate g i = d-e
    rw [hi,hj,div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,← sub_div,
      div_eq_iff (pow_ne_zero q (pow_ne_zero 2 nu)),← scale,eq]

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
  [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)

/-- Two verified real specializations give the required global obstruction. -/
theorem diagonal {s t g : ZMod ℓ} (ok : Checks p q ℓ s t g) : DiagonalSieve hz q := by
  rintro a b u hab hs ⟨y,hy⟩
  obtain ⟨φ,hφ⟩ := place hz ok.1 ok.2.1 s ok.2.2.1 ok.2.2.2.1
  obtain ⟨ψ,hψ⟩ := place hz ok.1 ok.2.1 t ok.2.2.2.2.1 ok.2.2.2.2.2.1
  apply impossible ok (a := (a : ZMod ℓ)) (b := (b : ZMod ℓ)) (u := (u : ZMod ℓ))
    (x := φ y) (y := ψ y) hab.intCast
  · rw [← Int.cast_add,← Int.cast_pow,hs]
  · simpa only [quadratic,map_pow,map_add,map_sub,map_mul,map_intCast,map_ofNat,hφ] using
      congrArg φ hy
  · simpa only [quadratic,map_pow,map_add,map_sub,map_mul,map_intCast,map_ofNat,hψ] using
      congrArg ψ hy

section Example
scoped instance : Fact (Nat.Prime 5) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 1093) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 17489) := ⟨by norm_num⟩

/-- The original scalar test genuinely fails at the Wieferich prime 1093. -/
theorem exception : VariableScalarLift.EqualException 5 1093 0 := by
  unfold VariableScalarLift.EqualException
  decide +kernel

theorem checked : Checks 5 1093 17489 4914 12574 1026 := by decide +kernel

/-- The failed scalar has a verified substitute. The remaining hypotheses
of the equation criterion, including unit detection, are separate. -/
theorem diagonal_5_1093 {F : Type*} [Field F] [NumberField F] [IsCMField F]
    [IsCyclotomicExtension {5} ℚ F] {w : F} (hw : IsPrimitiveRoot w 5) :
    DiagonalSieve hw 1093 :=
  diagonal hw checked

/-- All new scalar conditions hold in this example, while the old
unramified condition contradicts the computed equality. -/
theorem strict_5_1093 {F : Type*} [Field F] [NumberField F] [IsCMField F]
    [IsCyclotomicExtension {5} ℚ F] {w : F} (hw : IsPrimitiveRoot w 5) :
    Tests hw 1093 ∧ ¬ VariableSlopeSieve.Tests hw 1093 := by
  have ax : ¬ VariableScalarLift.AxisException 5 1093 := by
    unfold VariableScalarLift.AxisException
    decide +kernel
  have ram : ¬ VariableScalarLift.EqualException 5 1093 1 := by
    unfold VariableScalarLift.EqualException
    decide +kernel
  exact ⟨⟨by decide, fun _ => diagonal_5_1093 hw, fun ex => (ax ex).elim,
    fun ex => (ram ex).elim⟩, fun old => old.diagonal exception⟩

end Example

#print axioms diagonal
#print axioms exception
#print axioms checked
#print axioms diagonal_5_1093
#print axioms strict_5_1093

end
end Proofs.Beal.VariableDiagonalChecks
