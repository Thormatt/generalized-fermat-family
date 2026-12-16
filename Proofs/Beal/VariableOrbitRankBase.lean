module

public import Proofs.Beal.VariableOrbitRankFourier
import Mathlib.Tactic

/-! # The odd Jacobi certificate implies independence on separated labels

The weighted row of the signed exponential transform is precisely the
tangent multiplied by -p. Orthogonality recovers all coefficients once
the rows have been cancelled.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankBase
noncomputable section

open Finset VariableOrbitRayOrbitSum
open VariableOrbitRankOrbit (tangent)
open VariableOrbitRankFourier (wave)
open VariableOrbitRayFourier (residue oddPart)
open VariableOrbitJacobiLinear (Certificate)
set_option maxHeartbeats 1000000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K I : Type*} [Field K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ

theorem units (f : P → K) (zero : f 0 = 0) :
    (∑ i : U, f i) = ∑ i : P, f i := by
  rw [← sum_erase_add _ _ (mem_univ (0:P)),zero,add_zero]
  apply sum_bij (fun (i : U) _ => (i:P))
  · intro i _
    exact mem_erase.mpr ⟨Units.ne_zero i,mem_univ _⟩
  · exact fun _ _ _ _ e => Units.ext e
  · intro i hi
    exact ⟨Units.mk0 i (mem_erase.mp hi).1,mem_univ _,rfl⟩
  · exact fun _ _ => rfl

variable [Algebra (ZMod q) K]
local notation "ι" => algebraMap (ZMod q) K

theorem coefficient (q : ℕ) [Fact q.Prime] [Algebra (ZMod q) K]
    (hw : IsPrimitiveRoot w p) (a : P) :
    (∑ i : U, ((i:P).val:K) * (phase w (a*(i:P)) - phase w (-(a*(i:P))))) =
      -(p:K)*tangent w a := by
  rw [units (fun i => (i.val:K) * (phase w (a*i) - phase w (-(a*i)))) (by simp)]
  unfold tangent
  rw [← row (q:=q) hw]
  simp only [oddPart,residue,map_sub,map_natCast,sub_mul,mul_sub,sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg P) (fun i : P => ((-i).val:K) * phase w (a*i))]
  simp only [Equiv.neg_apply,neg_neg,mul_neg]

variable [Fintype I]

theorem projection (hw : IsPrimitiveRoot w p) (x : I → P) (c : I → Q) (b : P) :
    (∑ i : U, ((i:P).val:K) * wave w x (fun t => ι (c t)) (b*(i:P))) =
      -(p:K) * ∑ t, ι (c t) * tangent w (b*x t) := by
  unfold wave
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_left_comm,←coefficient q hw]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_neg,mul_right_comm b (i:P) (x t),mul_left_comm]

theorem independent (hw : IsPrimitiveRoot w p) (ne : p ≠ q) (large : 2 < q)
    (size : 2*orderOf ((q:P)^2) = p-1) {L : ℕ → ℕ} (base : Certificate q (-1:U) L)
    (x : I → P) (inj : Function.Injective x) (op : ∀ i j, x i ≠ -x j) :
    LinearIndependent Q (fun i => tangent w (x i)) := by
  have nc (n : ℕ) (nd : ¬q ∣ n) : (n:K) ≠ 0 := by
    rw [←map_natCast ι]
    exact (map_ne_zero_iff _ (algebraMap Q K).injective).mpr ((ZMod.natCast_eq_zero_iff n q).not.mpr nd)
  have np := nc p (by rw [Nat.dvd_prime hp.out]; exact not_or.mpr ⟨hq.out.ne_one,ne.symm⟩)
  have two : (2:K) ≠ 0 := by
    exact_mod_cast nc 2 (Nat.not_dvd_of_pos_of_lt (by decide) large)
  have zq : (q:K) = 0 := by rw [←map_natCast ι,ZMod.natCast_self,map_zero]
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c eq i
  simp only [Algebra.smul_def] at eq
  apply (map_eq_zero_iff ι (algebraMap Q K).injective).mp
  refine VariableOrbitRankFourier.recover hw np x (fun t => ι (c t)) inj op ?_ i
  refine VariableOrbitRankFourier.cancel two zq base _ (VariableOrbitRankFourier.odd w x _) ?_
  intro b
  rw [projection hw,VariableOrbitRankOrbit.all hw size x c eq (Units.ne_zero b),mul_zero]

#print axioms coefficient
#print axioms projection
#print axioms independent

end
end Proofs.Beal.VariableOrbitRankBase
