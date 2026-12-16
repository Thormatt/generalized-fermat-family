module

public import Proofs.Beal.VariableOrbitGeneralTwist
public import Proofs.Beal.VariableOrbitGeneralParity
public import Proofs.Beal.VariableOrbitProgressionFourier
import Mathlib.Tactic

/-! # Fold the short Fourier sum for all distinct right primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGeneralWindow
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset Polynomial
open VariableOrbitGeneralIntervals
open VariableOrbitGeneralTwist (upper)
open VariableOrbitGeneralParity (complement)
open VariableOrbitSafeIntervals (window)
open VariableOrbitProgressionTwist (moment)
open VariableOrbitProgressionWindow (powers)
open VariableOrbitProgressionFourier (short split_iff)
open VariableOrbitProgressionConvolution (two_ne)
variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (ne : p≠q) (safe : p=2*r+1) (ro : Odd r) (odd : Odd q)
    {g : ZMod q} (hg : IsPrimitiveRoot g (q-1))
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ

include ne safe ro odd
theorem symmetry (k : ℕ) (le : k ≤ q) : (window q p (q-k):Q) = window q p k := by
  apply mul_left_cancel₀ (nz ne r)
  apply neg_injective
  rw [←reflected ne safe ro,←upper ne safe ro odd]
  refine sum_congr rfl fun i _ => ?_
  have pos := hq.out.pos
  have c := complement ne i
  simp only [show index q (-i) < q-k ↔ k ≤ index q i by omega]

include hg

theorem fold (j : ℕ) :
    moment p q (2*j) =
    2*∑ i ∈ range ((q-1)/2), (g^i)^(2*j) * window q p (g^i).val := by
  obtain ⟨m,hm⟩ := odd
  have split : q-1=m+m := by omega
  have half : (q-1)/2=m := by omega
  have pos : 0 < q-1 := Nat.sub_pos_of_lt hq.out.one_lt
  have neg : g^m= -1 := (IsPrimitiveRoot.pow pos hg
    (show q-1=m*2 by omega)).eq_neg_one_of_two_right
  rw [powers hg,half,split,sum_range_add,two_mul (∑ i ∈ range m, (g^i)^(2*j) * window q p (g^i).val),
    add_right_inj]
  refine sum_congr rfl fun i _ => ?_
  have nz : (g^i)≠0 := pow_ne_zero i (hg.ne_zero pos.ne')
  let _ : NeZero (g^i) := ⟨nz⟩
  rw [pow_add,neg,neg_one_mul,ZMod.val_neg_of_ne_zero (g^i),
    symmetry ne safe ro (show Odd q from ⟨m,hm⟩) _ (g^i).val_lt.le]
  simp only [pow_mul,neg_sq]

theorem evaluate (j : ℕ) : moment p q (2*j)=2*(short p g).eval ((g^2)^j) := by
  rw [fold ne safe ro odd hg]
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
  simp only [evaluate ne safe ro odd hg,mul_ne_zero_iff,ne_eq,two_ne odd,
    not_false_eq_true,true_and]

#print axioms symmetry
#print axioms fold
#print axioms evaluate
#print axioms criterion

end
end Proofs.Beal.VariableOrbitGeneralWindow
