module

public import Proofs.Beal.VariableOrbitProgressionWindow
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! # One polynomial of length (q−1)/2 for the interval moments -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionFourier
open Finset Polynomial VariableOrbitSafeIntervals VariableOrbitProgressionTwist
open VariableOrbitProgressionConvolution (two_ne)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (large : q < p) (cls : (p:ZMod q)= -1)
    (odd : Odd q) {g : ZMod q} (hg : IsPrimitiveRoot g (q-1))
local notation "Q" => ZMod q

def short (p : ℕ) [Fact p.Prime] (g : Q) : Q[X] :=
  ∑ i ∈ range ((q-1)/2), C (window q p (g^i).val : Q) * X^i

theorem split_iff {K : Type*} [Field K] {n : ℕ} {z : K} (hn : 0 < n)
    (hz : IsPrimitiveRoot z n) (F : K[X]) :
    IsCoprime F (X^n-1) ↔ ∀ i < n, F.eval (z^i)≠0 := by
  have sp := X_pow_sub_C_eq_prod hz hn (one_pow n)
  simp only [mul_one,C_1] at sp
  rw [sp,IsCoprime.prod_right_iff]
  refine forall_congr' fun i => ?_
  rw [mem_range]
  refine forall_congr' fun _ => ?_
  rw [isCoprime_comm,(irreducible_X_sub_C _).coprime_iff_not_dvd,dvd_iff_isRoot]
  rfl

include safe ro large cls odd hg

theorem evaluate (j : ℕ) : moment p q (2*j)=2*(short p g).eval ((g^2)^j) := by
  rw [VariableOrbitProgressionWindow.fold safe ro large cls odd hg]
  change _ = 2 * evalRingHom ((g^2)^j) (short p g)
  rw [short,map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change _ = eval _ _
  rw [eval_mul,eval_C,eval_pow,eval_X,←pow_mul g 2 j,pow_right_comm,mul_comm]

theorem criterion :
    IsCoprime (short p g) (X^((q-1)/2)-1) ↔ ∀ j < (q-1)/2, moment p q (2*j)≠0 := by
  have split : q-1=2*((q-1)/2) := by obtain ⟨m,hm⟩ := odd; omega
  have pos : 0 < q-1 := Nat.sub_pos_of_lt hq.out.one_lt
  have hz := IsPrimitiveRoot.pow pos hg split
  rw [split_iff (by omega : 0 < (q-1)/2) hz]
  simp only [evaluate safe ro large cls odd hg,mul_ne_zero_iff,ne_eq,two_ne odd,
    not_false_eq_true,true_and]

#print axioms split_iff
#print axioms evaluate
#print axioms criterion
end
end Proofs.Beal.VariableOrbitProgressionFourier
