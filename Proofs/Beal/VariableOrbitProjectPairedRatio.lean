module

public import Proofs.Beal.VariableOrbitProjectOrdinates
import Mathlib.Tactic

/-! # Multiplicative passage from ordinary graphs to a split signed ratio -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectPairedRatio
open Polynomial VariableCover VariableGraph VariableSplitSymbol VariableOrbitProjectOrdinates
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

variable {k : Type*} [Field k] {q : ℕ} [Fact q.Prime]
    {β d : k} [IsDedekindDomain (Cover q d)]
local notation "I₀" => (Ideal (Cover q d))⁰
variable (L : Type*) [Field L] [Algebra k L]
local notation "i" => algebraMap k L

def Factors (I : I₀) : Prop :=
  ∃ (P : k[X]) (s : Multiset L), P ≠ 0 ∧
    Ideal.relNorm k[X] (I : Ideal (Cover q d)) = Ideal.span {P} ∧
    P.map i = rootPoly s ∧ Ordinary q (i d) s

variable {L}

theorem Factors.mul {I J : I₀} (h : Factors L I) (k' : Factors L J) : Factors L (I*J) := by
  obtain ⟨p,s,np,hp,ep,sp⟩ := h
  obtain ⟨r,t,nr,hr,er,st⟩ := k'
  refine ⟨p*r,s+t,mul_ne_zero np nr,?_,?_,?_⟩
  · rw [Submonoid.coe_mul,map_mul,hp,hr,Ideal.span_singleton_mul_span_singleton]
  · rw [Polynomial.map_mul,ep,er]
    simp only [rootPoly,Multiset.map_add,Multiset.prod_add]
  intro b hb
  exact (Multiset.mem_add.mp hb).elim (sp b) (st b)

theorem Factors.pow {I : I₀} (h : Factors L I) (n : ℕ) : Factors L (I^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨1,0,one_ne_zero,?_,?_,?_⟩
    · rw [Submonoid.coe_one,map_one,Ideal.span_singleton_one,Ideal.one_eq_top]
    · simp [rootPoly]
    · simp [Ordinary]
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem signed [CharZero k] [Fact (Odd q)] (hb : β^2 = d) (ne : β ≠ 0)
    {I : I₀} {P : k[X]} (np : P ≠ 0)
    (span : Ideal.relNorm k[X] (I : Ideal (Cover q d)) = Ideal.span {P})
    {s : Multiset L} (ep : P.map i = rootPoly s)
    (points : Ordinary q (i d) s)
    (trivial : VariableSplitSigned.signedCharacter q hb ne (ClassGroup.mk0 I) = 1) :
    ∃ w : L, w^q = (s.map (fun b => b - i β)).prod / (s.map (fun b => b + i β)).prod := by
  let p : k[X]⁰ := ⟨P,mem_nonZeroDivisors_of_ne_zero np⟩
  have ev (b : k) : i (P.eval b) =
      (-1:L)^s.card * (s.map (fun a => a - i b)).prod := by
    rw [←eval_map_apply,ep]
    simpa only [eval_X,ordinatePoly,rootPoly] using ordinate_eval s X (i b)
  have nz (b : k) (e : b^2=d) : P.eval b ≠ 0 := by
    have prod : (s.map (fun a => a - i b)).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro h
      obtain ⟨a,ha,eq⟩ := Multiset.mem_map.mp h
      exact away points (e:=i b) (by rw [←map_pow,e]) a ha eq
    intro z
    have h := ev b
    rw [z,map_zero] at h
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) prod h.symm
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

#print axioms Factors.mul
#print axioms Factors.pow
#print axioms signed

end
end Proofs.Beal.VariableOrbitProjectPairedRatio
