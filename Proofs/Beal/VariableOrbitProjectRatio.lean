module

public import Proofs.Beal.VariableOrbitProjectRemove
import Mathlib.Tactic

/-! # Recovering the signed ratio on an ordinary split divisor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectRatio
open Polynomial VariableCover VariableGraph VariableSplitSymbol
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 750000

variable {k L : Type*} [Field k] [Field L] [Algebra k L]
    [CharZero k] {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
    {β d : k} [IsDedekindDomain (Cover q d)]
local notation "i" => algebraMap k L

/-- A product of ordinary ordinate factors evaluates away from zero on
both branch ordinates. No distinctness assumption on the multiset is used. -/
theorem signed (hb : β^2 = d) (ne : β ≠ 0)
    {I : (Ideal (Cover q d))⁰} {P : k[X]} (np : P ≠ 0)
    (span : Ideal.relNorm k[X] (I : Ideal (Cover q d)) = Ideal.span {P})
    {s : Multiset L} {v : L[X]} (ep : P.map i = ordinatePoly s v)
    (points : ∀ a ∈ s, a ≠ 0 ∧ a^q = (v.eval a)^2 - i d)
    (trivial : VariableSplitSigned.signedCharacter q hb ne (ClassGroup.mk0 I) = 1) :
    ∃ w : L, w^q = (s.map (fun a => v.eval a - i β)).prod /
      (s.map (fun a => v.eval a + i β)).prod := by
  let p : k[X]⁰ := ⟨P,mem_nonZeroDivisors_of_ne_zero np⟩
  have ev (b : k) : i (P.eval b) =
      (-1:L)^s.card * (s.map (fun a => v.eval a - i b)).prod := by
    rw [←eval_map_apply, ep, ordinate_eval]
  have nz (b : k) (e : b^2=d) : P.eval b ≠ 0 := by
    have prod : (s.map (fun a => v.eval a - i b)).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro h
      obtain ⟨a,ha,eq⟩ := Multiset.mem_map.mp h
      obtain ⟨na,curve⟩ := points a ha
      exact pow_ne_zero q na (by rw [curve,sub_eq_zero.mp eq,←map_pow,e,sub_self])
    intro h
    have z := ev b
    rw [h,map_zero] at z
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) prod z.symm
  rw [VariableSplitSigned.signedCharacter, ElevenKummerHom.descendIdealHom_mk0] at trivial
  change QuotientGroup.mk' (powers q k) (ratio ne (normGenerator I)) = 1 at trivial
  rw [VariableSplitSigned.generator_eq ne I p span] at trivial
  obtain ⟨t,ht⟩ := (QuotientGroup.eq_one_iff _).mp trivial
  change t^q=ratio ne p at ht
  refine ⟨i (t : k),?_⟩
  rw [←map_pow,←Units.val_pow_eq_pow_val,ht,unramified ne p (nz β hb)
    (nz (-β) ((neg_sq β).trans hb)),map_div₀]
  change i (P.eval β) / i (P.eval (-β)) = _
  rw [ev,ev,mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
  simp only [map_neg,sub_neg_eq_add]

#print axioms signed
end
end Proofs.Beal.VariableOrbitProjectRatio
