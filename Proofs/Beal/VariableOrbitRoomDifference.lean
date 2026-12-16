module

public import Proofs.Beal.VariableOrbitRoomWeighted
public import Proofs.Beal.VariableOrbitRoomEval
import Mathlib.Tactic

/-! # Detect the projected difference by a single even derivative -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomDifference
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRoomDigit (Digit separate)
open VariableOrbitRoomWeighted (total digit)
open VariableOrbitRoomEval (pair cross cross_map Test)
open VariableOrbitRoomRoot (twist)
open VariableOrbitRoomJacobi (Table)
open VariableAwayFields (Range)
open VariableLocalMatrix (reduce)
open PowerSeries
open scoped PowerSeries

variable {p q ℓ : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [Fact ℓ.Prime]
    (t : Table (p*q) q ℓ) {K : Type} [Field K] [CharP K q] {u v : K} {n : ℕ}
local notation "G" => twist p q t.F

def score (n : ℕ) (u : K) : K := total t n u - total t n (u^(p-1))

theorem even_pair (h : Range p q) (hu : IsPrimitiveRoot u p) (ev : Even (n+1)) :
    Digit q n (pair q G (C u) (1+X)) (2 * total t n u) := by
  have d := (digit t h hu 1 n).mul (digit t h hu (q-1) n)
  rw [Nat.cast_one,one_pow,one_mul,Nat.cast_sub hq.out.one_le,Nat.cast_one,
    CharP.cast_eq_zero K q,zero_sub,ev.neg_one_pow,one_mul,←two_mul] at d
  simp only [VariableOrbitRoomInverse.W,pow_one] at d
  exact d

def series (u v : K) := cross p q G (C u) (C v) (1+X)

theorem whole (h : Range p q) (hu : IsPrimitiveRoot u p) (hv : IsPrimitiveRoot v p)
    (ev : Even (n+1)) :
    Digit q n (series t u v) (2 * total t n u + 2 * total t n (v^(p-1))) := by
  have big := hp.out.one_lt
  have cp := (Nat.coprime_of_lt_prime (n:=p-1) (by omega) (by omega) hp.out).symm
  rw [series,cross,←map_pow]
  exact (even_pair t h hu ev).mul (even_pair t h (hv.pow_of_coprime _ cp) ev)

omit [CharP K q] in
theorem mod_q (u v : K) : reduce q K (series t u v) = VariableOrbitRoomEval.jet p q G u v := by
  rw [series,cross_map,map_add,map_one]; rfl

omit [CharP K q] in
theorem origin (u v : K) : constantCoeff (series t u v) = VariableOrbitRoomEval.residue p q G u v := by
  rw [series,cross_map]
  simp [VariableOrbitRoomEval.residue]

theorem test (h : Range p q) (hu : IsPrimitiveRoot u p) (ev : Even (n+1)) (low : n+3 ≤ q)
    (live : score t n (u^q) ≠ score t n u) : Test p q G u := by
  have hv := hu.pow_of_coprime q ((Nat.coprime_primes hq.out hp.out).mpr h.ne)
  have a := whole t h hu hv ev
  have d := whole t h hv hu ev
  have two : (2:K) ≠ 0 := by
    have h2 := (CharP.cast_eq_zero_iff K q 2).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa using h2
  have ne : 2 * total t n (u^q) + 2 * total t n (u^(p-1)) ≠
      2 * total t n u + 2 * total t n ((u^q)^(p-1)) := by
    intro eq
    rw [←mul_add,←mul_add] at eq
    apply live
    rw [score,score,sub_eq_sub_iff_add_eq_add]
    exact mul_left_cancel₀ two eq
  have s := separate low d a ne
  rw [origin,origin,mod_q,mod_q] at s
  exact ⟨by rw [←origin]; exact a.1,s⟩

#print axioms whole
#print axioms test

end
end Proofs.Beal.VariableOrbitRoomDifference
