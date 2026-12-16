module

public import Proofs.Beal.VariableOrbitRayShiftDouble
import Mathlib.Tactic

/-! # The obstruction from an orbit of doubling

If a power of Frobenius acts by doubling on the real roots, vanishing of
an infinity shift forces the axis shift to be an eigenvector of eigenvalue
two. A real doubling period m then forces either axis vanishing or q | 2^m−1.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftOrder
open VariableWitt VariableCusp VariableSplitWitt VariableOrbitRayShiftDouble
open VariableOrbitRayShiftDigit
noncomputable section
set_option maxHeartbeats 1600000

theorem orbit {K : Type*} [Field K] (σ : K →+* K) (A : ℕ → K)
    (step : ∀ j, σ (A j) = A (j+1)) {m : ℕ} (period : A m = A 0)
    {c : K} (fixed : σ c = c) (zero : A 1 - 2 * A 0 + c = 0) :
    ((2:K)^m-1)*(A 1-A 0)=0 := by
  have eigen : σ (A 1-A 0)=2*(A 1-A 0) := by
    have h := congrArg σ zero
    rw [map_add,map_sub,map_mul,map_ofNat,step 0,fixed,map_zero] at h
    rw [map_sub,step 0]
    linear_combination h - zero
  have diff (j : ℕ) : A (j+1) - A j = 2^j*(A 1-A 0) := by
    induction j with
    | zero => rw [pow_zero,one_mul]
    | succ j ih =>
      have e := congrArg σ ih
      rw [map_sub,step,step,map_mul,map_pow,map_ofNat,eigen] at e
      rw [e,pow_succ,mul_assoc]
  have e := diff m
  rw [←step,period,step] at e
  rw [sub_mul,one_mul,←e,sub_self]

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharP K q] [Finite K] {w : K}
    (h : VariableAwayFields.Range p q) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    {n m : ℕ}

theorem by_period (double : w^(q^n) = w^2 ∨ w^(q^n) = (w^2)⁻¹)
    (period : w^(2^m) = w ∨ w^(2^m) = w⁻¹) (avoid : ¬ q ∣ 2^m-1)
    (yes : Shift h .axis odd hw) (br : Branch) : Shift h br odd hw := by
  by_cases off : br = .axis
  · exact off.symm ▸ yes
  let σ := iterateFrobenius K q n
  let A (j : ℕ) := d q (w^(2^j))
  let c := (VariableOrbitRayShiftDouble.constant p q br:K)*D (p:W q K)
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp.out).mpr h.odd.ne
  have step (j : ℕ) : σ (A j)=A (j+1) := by
    dsimp only [σ,A]
    rw [iterateFrobenius_def,←d_frob,←pow_mul,mul_comm, pow_mul]
    rcases double with e | e
    · rw [e,←pow_mul,←pow_succ']
    · rw [e,inv_pow,←pow_mul,←pow_succ',d_inv odd
        (hw.pow_of_coprime (2^(j+1)) (cop.pow_left _))]
  have loop : A m = A 0 := by
    dsimp only [A]
    rw [pow_zero,pow_one]
    rcases period with e | e
    · rw [e]
    · rw [e,d_inv odd hw]
  have fixed : σ c = c := by
    dsimp only [σ,c]
    rw [map_mul,map_intCast,iterateFrobenius_def,←iterate,map_natCast]
  unfold Shift at *
  rw [axis] at yes
  rw [infinity h odd hw br off]
  intro zero
  have fail : A 1 - 2*A 0 + c = 0 := by
    dsimp only [A]
    rw [pow_one,pow_zero,pow_one]
    exact zero
  have annih := orbit σ A step loop fixed fail
  have nonzero : ((2:K)^m-1)≠0 := by
    have e : (↑(2^m-1:ℕ):K)≠0 := mt (CharP.cast_eq_zero_iff K q _).mp avoid
    rw [Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ)≤2)),Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_one] at e
    exact e
  have dead := (mul_eq_zero.mp annih).resolve_left nonzero
  dsimp only [A] at dead
  rw [pow_one,pow_zero,pow_one] at dead
  exact yes dead

theorem by_order (double : w^(q^n) = w^2 ∨ w^(q^n) = (w^2)⁻¹)
    (avoid : ¬ q ∣ 2^orderOf (2:ZMod p)-1)
    (yes : Shift h .axis odd hw) (br : Branch) : Shift h br odd hw := by
  apply by_period h odd hw double _ avoid yes br
  left
  have eq : 2^orderOf (2:ZMod p) ≡ 1 [MOD p] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    exact pow_orderOf_eq_one _
  rw [pow_eq_pow_mod _ hw.pow_eq_one,show 2^orderOf (2:ZMod p) % p = 1%p from eq,
    Nat.mod_eq_of_lt hp.out.one_lt,pow_one]

#print axioms orbit
#print axioms by_period
#print axioms by_order
end
end Proofs.Beal.VariableOrbitRayShiftOrder
