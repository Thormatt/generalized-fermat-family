module

public import Proofs.Beal.VariableOrbitRayDifference
public import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic

/-! # Frobenius motion over the full initial residue degree

Over a finite initial field K the increment of a weighted signed digit
under the card K power is minus twice the shift times the trace of
the first normalized moment. The other moments cancel without any
individual prime-field hypothesis.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTrace
open Finset VariableCharacter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500

variable {q : ℕ} [hq : Fact q.Prime] {K L : Type*} [Field K] [Field L]
    [Finite K] [Algebra (ZMod q) K] [CharP L q] (incl : K →+* L)

theorem size : Nat.card K = q^Module.finrank (ZMod q) K := by
  rw [Module.natCard_eq_pow_finrank (K:=ZMod q),Nat.card_zmod]

theorem first {B : K} {G : L} (h : incl B=G-G^q) :
    incl (algebraMap (ZMod q) K (Algebra.trace (ZMod q) K B)) =
      G-G^(Nat.card K) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,Nat.card_zmod,map_sum,size (q:=q)]
  have e (j : ℕ) : incl (B^(q^j)) = G^(q^j) - G^(q^(j+1)) := by
    rw [map_pow,h,←iterateFrobenius_def,map_sub,iterateFrobenius_def,
      iterateFrobenius_def,←pow_mul,pow_succ']
  simp_rw [e]
  simpa only [pow_zero,pow_one] using
    sum_range_sub' (fun j => G^(q^j)) (Module.finrank (ZMod q) K)

theorem moved {B : K} {G : L} (h : incl B=G-G^q) :
    G^q - (G^q)^(Nat.card K) =
      incl (algebraMap (ZMod q) K (Algebra.trace (ZMod q) K B)) := by
  rw [pow_right_comm,←sub_pow_char,←first incl h,←map_pow,←map_pow,ZMod.pow_card]

theorem increment {s B M : K} {G b : L}
    (h : incl B=G-G^q) (digit : b=2*(incl s*G^q-incl M)) :
    b^(Nat.card K)-b =
      -2*incl s*incl (algebraMap (ZMod q) K (Algebra.trace (ZMod q) K B)) := by
  let σ := iterateFrobenius L q (Module.finrank (ZMod q) K)
  have e (u : L) : u^(Nat.card K)=σ u := by rw [size (q:=q)];rfl
  have fixed (c : K) : σ (incl c) = incl c := by
    let _ := Fintype.ofFinite K
    rw [←e,←map_pow,Nat.card_eq_fintype_card,FiniteField.pow_card]
  rw [digit,e,map_mul,map_ofNat,map_sub,map_mul,fixed,fixed,←e,←moved incl h]
  ring

omit [Finite K] [Algebra (ZMod q) K] hq [CharP L q] in
theorem map_shift (q : ℕ) (E : K) : shift q (incl E) = incl (shift q E) := by
  simp only [shift,map_sub,map_sum,map_inv₀,map_natCast]

theorem difference {I : Type*} (t : Finset I) (weight : I → ℤ) (x : I → L)
    (E : K) {v : ℕ → K} (mom : ∀ j < q/2, combine t weight x (moment q j)=incl (v j)) :
    (combine t weight x (signedDigit q (incl E)))^(Nat.card K) -
      combine t weight x (signedDigit q (incl E)) =
      -2*shift q (incl E)*incl (algebraMap (ZMod q) K (Algebra.trace (ZMod q) K (v 0))) := by
  have pos : 0<q/2 := by have := hq.out.two_le;omega
  have first := combine_first t weight x hq.out
  rw [mom 0 pos] at first
  have digit := combine_digit t weight x hq.out (incl E)
  rw [sum_congr rfl (fun j hj => mom j (mem_range.mp hj)),←map_sum,map_shift] at digit
  rw [map_shift]
  exact increment incl first digit

include q in
/-- Every traversal of the initial residue field adds the same digit. -/
theorem iterate {b u : L} (step : b^(Nat.card K)-b=u) (fixed : u^(Nat.card K)=u)
    (n : ℕ) : b^(Nat.card K^n)-b = (n:L)*u := by
  let σ := iterateFrobenius L q (Module.finrank (ZMod q) K)
  have e (x : L) : σ x=x^(Nat.card K) := by rw [size (q:=q)];rfl
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg σ ih
    rw [map_sub,map_mul,map_natCast,e,e,e,fixed] at h
    rw [pow_succ,pow_mul,Nat.cast_add,Nat.cast_one]
    linear_combination h + step

theorem period {B E : K} {b : L} (odd : 2<q)
    (step : b^(Nat.card K)-b =
      -2*shift q (incl E)*incl (algebraMap (ZMod q) K (Algebra.trace (ZMod q) K B)))
    (n : ℕ) : b^(Nat.card K^n)=b ↔
      q ∣ n ∨ shift q E=0 ∨ Algebra.trace (ZMod q) K B=0 := by
  let _ := Fintype.ofFinite K
  have two : (2:K)≠0 := by
    have hchar : CharP K q := charP_of_injective_ringHom (algebraMap (ZMod q) K).injective q
    have nz : ((2:ℕ):K)≠0 := by
      rw [Ne,CharP.cast_eq_zero_iff K q]
      exact Nat.not_dvd_of_pos_of_lt (by decide) odd
    exact_mod_cast nz
  let u := -2*shift q E*algebraMap (ZMod q) K (Algebra.trace (ZMod q) K B)
  have e : b^(Nat.card K)-b=incl u := by
    rw [step,map_shift]
    simp only [u,map_mul,map_neg,map_ofNat]
  have f : (incl u)^(Nat.card K)=incl u := by
    rw [←map_pow,Nat.card_eq_fintype_card,FiniteField.pow_card]
  rw [←sub_eq_zero,iterate (q:=q) e f n,mul_eq_zero,CharP.cast_eq_zero_iff L q,
    map_eq_zero_iff incl incl.injective]
  simp [u,two]

#print axioms iterate
#print axioms period
#print axioms first
#print axioms moved
#print axioms increment
#print axioms difference
end
end Proofs.Beal.VariableOrbitRayTrace
