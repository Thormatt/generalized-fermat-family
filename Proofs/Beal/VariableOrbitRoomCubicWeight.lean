module

public import Proofs.Beal.VariableOrbitRoomCubicDegree
public import Proofs.Beal.VariableOrbitRoomCubicComplement
public import Proofs.Beal.VariableOrbitRankInfinityFactor
public import Proofs.Beal.VariableOrbitRankInfinityFunctional
import Mathlib.Tactic

/-! # The logarithmic derivative of the cubic cross product detects the first label -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicWeight
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 7400

/-- The first quotient uses labels 7,4 against 1,8, the second 5,6,4 against 2,3,8. -/
def weight {G : Type*} [AddCommGroup G] (f : ℕ → G) : G :=
  ((f 7+f 4)-(f 1+f 8))+(((f 5+f 6)+f 4)-((f 2+f 3)+f 8))

theorem map_weight {G H : Type*} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H)
    (f : ℕ → G) : φ (weight f) = weight (fun n => φ (f n)) := by
  simp only [weight,map_add,map_sub]

theorem evaluate {K : Type*} [Field K] (f : ℕ → K) {x y : K}
    (hit : f 1=y-x) (miss : ∀ n, 1<n → n≤8 → f n=y) : weight f = x := by
  have e (i : ℕ) (h : 1 < i ∧ i≤8) := miss i h.1 h.2
  simp only [weight,hit,e 8 (by decide),e 7 (by decide),e 6 (by decide),
    e 5 (by decide),e 4 (by decide),e 3 (by decide),e 2 (by decide)]
  ring

open VariableAmbient VariableWitt
open VariableOrbitRoomCubicOrient (C)
open VariableOrbitRoomCubicDegree (square)
open VariableOrbitRankInfinityFactor (At teich simple)
open VariableOrbitRankInfinityFunctional (cut atom annihilate)
open VariableFoldedMatrix
open VariableOrbitRayShiftDouble (d)
open VariableOrbitRayUnitFold (vector)
open VariableOrbitRayUnitDual (Dual)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharP K q] [Finite K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "ι" => ZMod.castHom (dvd_refl q) K

def digit (q : ℕ) [Fact q.Prime] [CharP K q] (z : K) :=
  weight (fun n => d q (z^n))

variable (hw : IsPrimitiveRoot w p)
include hw

theorem product (odd : Odd q) (big : 32<p) :
    At (C (Z q w)*(1-C (Z q w))) (digit q (w^2)) := by
  have hz := square hw big
  have z : At (Z q (w^2)) 0 := by simpa only [pow_one] using teich (q:=q) hz 1
  have r (n : ℕ) (valid : 0 < n ∧ n≤8) :=
    simple (q:=q) hz valid.1 (lt_of_le_of_lt valid.2 (by omega))
  have sq : (Z q w)^2=Z q (w^2) := by rw [Z,Z,liftRoot_pow,map_pow]
  obtain ⟨a,b⟩ := VariableOrbitRoomCubicComplement.formulas sq z.ne
    (r 1 (by decide)).ne (r 2 (by decide)).ne (r 3 (by decide)).ne (r 8 (by decide)).ne
  have f := ((r 7 (by decide)).mul (r 4 (by decide))).div
    (z.mul ((r 1 (by decide)).mul (r 8 (by decide))))
  have s := ((((r 5 (by decide)).mul (r 6 (by decide))).mul (r 4 (by decide))).neg odd).div
    (z.mul (((r 2 (by decide)).mul (r 3 (by decide))).mul (r 8 (by decide))))
  rw [b,a]
  simpa only [digit,weight,zero_add] using f.mul s

variable {D : DigitData p q} {L : ZMod p → ZMod q} {c : ZMod q}
    (dual : Dual (vector D) L c)
include dual

theorem detect (big : 32<p) : cut L w (digit q) = (p:K) := by
  have as_weight : (digit q : K → K) = weight (fun n z => d q (z^n)) := rfl
  rw [as_weight,map_weight]
  apply evaluate (y:=(p:K)*ι c)
  · rw [atom hw dual (by simp : ((1:ℕ):P)≠0),ite_eq_left (Or.inl Nat.cast_one),map_sub,map_one]
    ring
  · intro n lt le
    have nz : (n:P)≠0 := (ZMod.natCast_eq_zero_iff _ p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have miss : ¬ ((n:P)=1 ∨ (n:P)= -1) := by
      rintro (eq|eq)
      · have e := congrArg ZMod.val eq
        rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_one] at e
        omega
      · have bad : p ∣ n+1 := (ZMod.natCast_eq_zero_iff _ _).mp
          (by rw [Nat.cast_add,Nat.cast_one,eq,neg_add_cancel])
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) bad
    rw [atom hw dual nz,ite_eq_right miss,zero_sub,map_neg,mul_neg,neg_neg]

theorem live (ne : p≠q) (big : 32<p) :
    ¬ ∀ z : K, IsPrimitiveRoot z p → digit q z=0 := by
  intro e
  have nz := (CharP.cast_eq_zero_iff K q p).not.mpr
    (hq.out.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq.out hp.out).mpr ne.symm))
  have van := annihilate hw dual _ e
  rw [detect hw dual big] at van
  exact nz van

#print axioms product
#print axioms detect
#print axioms live

end
end Proofs.Beal.VariableOrbitRoomCubicWeight
