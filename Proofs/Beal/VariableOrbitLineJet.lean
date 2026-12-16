module

public import Proofs.Beal.VariableOrbitRoomDifference
public import Proofs.Beal.VariableOrbitRoomJet
import Mathlib.Tactic

/-! # Detect a projected quotient at a single residue place -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLineJet
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableAmbient VariableIntegral
open VariableOrbitProjectResidue (red red_z red_xi)
open VariableOrbitRoomEval (pair pair_map)
open VariableOrbitRoomDigit (Digit separate)
open VariableOrbitRoomJacobi (Table)
open VariableOrbitRoomRoot (twist)
open VariableOrbitRoomDifference (score even_pair)
open VariableOrbitRoomJet (value)
open PowerSeries
open scoped PowerSeries

variable {p q : ℕ} [hq : Fact q.Prime]
    {K : Type} [Field K] [Finite K] [CharP K q] {w : K}

def factor (q : ℕ) [Fact q.Prime] {K : Type} [Field K] [Finite K] [CharP K q]
    (F : Polynomial ℤ) (w : K) (a : ℕ) : order q K :=
  pair q F (zOrder q w ^ a) (xiOrder q K)

theorem residue (F : Polynomial ℤ) (w : K) (a : ℕ) :
    red q K (factor q F w a) = constantCoeff (pair q F (C (w^a)) (1+X)) := by
  simp [factor,pair_map,red_z,red_xi]

theorem reduced (F : Polynomial ℤ) (w : K) (a : ℕ) :
    reduce q K (factor q F w a) =
      VariableLocalMatrix.reduce q K (pair q F (C (w^a)) (1+X)) := by
  rw [factor,pair_map,map_pow,reduce_z,reduce_xi,pair_map,map_add,map_one,←map_pow]
  rfl

theorem full (F : Polynomial ℤ) (w : K) (a : ℕ) :
    (factor q F w a : T q K) = pair q F (Z q w ^ a) (ξ q K) := by
  change (order q K).val.toRingHom (pair q F _ _) = _
  rw [pair_map,map_pow]
  exact congrArg (pair q F (Z q w ^ a)) (xi_val q K)

theorem obstruction {F : Polynomial ℤ} {n : ℕ} (low : n+3 ≤ q) {a b : K}
    (ha : Digit q n (pair q F (C w) (1+X)) a)
    (hb : Digit q n (pair q F (C (w^(p-1))) (1+X)) b) (ne : a ≠ b) :
    ¬ ∃ u : T q K, u^q = value p q F w := by
  rintro ⟨u,hu⟩
  have ny : red q K (factor q F w (p-1)) ≠ 0 := by
    rw [residue]
    exact hb.1
  have eq := VariableOrbitRoomScalar.equation (x:=factor q F w 1) ny
    ⟨u,by rw [full,full,pow_one]; exact hu⟩
  rw [residue,residue,reduced,reduced,pow_one] at eq
  exact separate low ha hb ne eq

variable [hp : Fact p.Prime] {ℓ : ℕ} [Fact ℓ.Prime]

theorem detect (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
    (t : Table (p*q) q ℓ) {n : ℕ} (ev : Even (n+1)) (low : n+3≤q)
    (live : score t n w ≠ 0) :
    ¬ ∃ u : T q K, u^q = value p q (twist p q t.F) w := by
  have big := hp.out.one_lt
  have cp := (Nat.coprime_of_lt_prime (n:=p-1) (by omega) (by omega) hp.out).symm
  have two : (2:K) ≠ 0 := by
    have h2 := (CharP.cast_eq_zero_iff K q 2).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa using h2
  exact obstruction low (even_pair t h hw ev) (even_pair t h (hw.pow_of_coprime _ cp) ev)
    (fun eq => live (sub_eq_zero.mpr (mul_left_cancel₀ two eq)))

#print axioms obstruction
#print axioms detect

end
end Proofs.Beal.VariableOrbitLineJet
