module

public import Proofs.Beal.VariableOrbitRankFourier
import Mathlib.Tactic

/-! # Independence of both phase sums and phase differences

All nonzero translates of a relation vanish by Frobenius and parity.
For the even sign this does not yet give vanishing at zero. Projection
at the missing frequency zero first recovers that last translate.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankPhase
noncomputable section

open Finset VariableOrbitRayOrbitSum
open VariableOrbitRankOrbit (direction inverse move)
open VariableOrbitRayOddConvolution (orthogonal)
set_option maxHeartbeats 1200000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K I : Type*} [Field K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q

def pair (w e : K) (x : P) : K := phase w x + e * phase w (-x)

theorem parity {e : K} (sq : e^2 = 1) (w : K) (x : P) :
    pair w e (-x) = e * pair w e x := by
  unfold pair
  rw [neg_neg,mul_add,←mul_assoc,←pow_two,sq,one_mul,add_comm]

variable [Fintype I]

theorem isolate (hw : IsPrimitiveRoot w p) (e : K)
    (x : I → P) (c : I → K) (a : P) :
    (∑ b : P, (∑ i, c i * pair w e (b*x i)) * phase w (b*(-a))) =
      ∑ i, c i * ((if x i = a then (p:K) else 0) +
        e * (if -x i = a then (p:K) else 0)) := by
  simp only [pair,sum_mul,mul_assoc,add_mul,←mul_neg,←add hw.pow_eq_one,←mul_add,
    ←sub_eq_add_neg]
  rw [sum_comm]
  simp_rw [←mul_sum,sum_add_distrib,←mul_sum,orthogonal hw,sub_eq_zero]

theorem recover (hw : IsPrimitiveRoot w p) (np : (p:K) ≠ 0) (e : K)
    (x : I → P) (c : I → K) (inj : Function.Injective x) (op : ∀ i j, x i ≠ -x j)
    (zero : ∀ b : P, b ≠ 0 → ∑ i, c i * pair w e (b*x i) = 0) (i : I) : c i = 0 := by
  classical
  have h : ∑ b : P, (∑ j, c j * pair w e (b*x j)) * phase w (b*(-x i)) =
      ∑ b : P, (∑ j, c j * pair w e (b*x j)) * phase w (b*(-0)) := by
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b = 0
    · rw [hb,zero_mul,zero_mul]
    · rw [zero b hb,zero_mul,zero_mul]
  have nx (j : I) : x j ≠ 0 := fun eq => op j j (by rw [eq,neg_zero])
  have no (j : I) : -x j ≠ x i := fun eq => op i j eq.symm
  rw [isolate hw,isolate hw] at h
  simp [inj.eq_iff,nx,no,mul_ite] at h
  exact h.resolve_right np

variable [Algebra (ZMod q) K]
local notation "ι" => algebraMap (ZMod q) K

theorem independent (hw : IsPrimitiveRoot w p) (ne : p ≠ q)
    (size : 2*orderOf ((q:P)^2) = p-1) {e : Q} (sq : e^2 = 1)
    (x : I → P) (inj : Function.Injective x) (op : ∀ i j, x i ≠ -x j) :
    LinearIndependent Q (fun i => pair w (ι e) (x i)) := by
  let _ : CharP K q := (CharP.charP_iff_prime_eq_zero hq.out).mpr
    (by rw [←map_natCast ι,ZMod.natCast_self,map_zero])
  have np : (p:K) ≠ 0 := by
    rw [←map_natCast ι]
    apply (map_ne_zero_iff _ (algebraMap Q K).injective).mpr
    rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_prime hp.out]
    exact not_or.mpr ⟨hq.out.ne_one,ne.symm⟩
  have sq' : (ι e)^2 = 1 := by rw [←map_pow,sq,map_one]
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c h i
  apply (map_eq_zero_iff ι (algebraMap Q K).injective).mp
  refine recover hw np (ι e) x (fun j => ι (c j)) inj op ?_ i
  intro b nz
  obtain ⟨n,eq⟩ := direction size nz
  have fixed (v : Q) : iterateFrobenius K q n (ι v) = ι v := by
    rw [←ZMod.natCast_zmod_val v,map_natCast,map_natCast]
  have act (a : P) : iterateFrobenius K q n (pair w (ι e) a) =
      pair w (ι e) ((q:P)^n*a) := by
    unfold pair
    rw [map_add,map_mul,fixed,iterateFrobenius_def,iterateFrobenius_def,
      ←move hw,←move hw,mul_neg]
  simp only [Algebra.smul_def] at h
  have turn := congrArg (iterateFrobenius K q n) h
  simp only [map_sum,map_mul,fixed,map_zero,act] at turn
  rcases eq with eq|eq
  · rwa [eq] at turn
  · simp only [eq,neg_mul,parity sq'] at turn
    have nz' : ι e ≠ 0 := by intro he; simp [he] at sq'
    apply mul_left_cancel₀ nz'
    rw [mul_zero,mul_sum]
    simp_rw [mul_left_comm (ι e)]
    exact turn

theorem positive (hw : IsPrimitiveRoot w p) (ne : p ≠ q)
    (size : 2*orderOf ((q:P)^2) = p-1)
    (x : I → P) (inj : Function.Injective x) (op : ∀ i j, x i ≠ -x j) :
    LinearIndependent Q (fun i => phase w (x i) + (phase w (x i))⁻¹) := by
  simpa only [pair,map_one,one_mul,inverse hw] using
    independent hw ne size (e:=(1:Q)) (one_pow _) x inj op

theorem negative (hw : IsPrimitiveRoot w p) (ne : p ≠ q)
    (size : 2*orderOf ((q:P)^2) = p-1)
    (x : I → P) (inj : Function.Injective x) (op : ∀ i j, x i ≠ -x j) :
    LinearIndependent Q (fun i => phase w (x i) - (phase w (x i))⁻¹) := by
  simpa only [pair,map_neg,map_one,neg_one_mul,inverse hw,sub_eq_add_neg] using
    independent hw ne size (e:=(-1:Q)) (by ring) x inj op

#print axioms isolate
#print axioms recover
#print axioms independent
#print axioms positive
#print axioms negative

end
end Proofs.Beal.VariableOrbitRankPhase
