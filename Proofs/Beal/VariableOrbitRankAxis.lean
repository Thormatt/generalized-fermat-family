module

public import Proofs.Beal.VariableOrbitRankPhase
public import Proofs.Beal.VariableOrbitRankCertified
import Mathlib.Tactic

/-! # Four shifted-axis inputs

Independent phase sums stay independent under a common nonzero scaling.
The concrete four labels avoid zero and both forbidden signs of one.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankAxis
noncomputable section

open VariableOrbitRayOrbitSum (phase)
set_option maxHeartbeats 800000

variable {p q : ℕ} {K I : Type*} [Field K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q

theorem separated (big : 32 < p) (x : I → ℕ)
    (short : ∀ i, 0 < x i ∧ x i ≤ 16) (inj : ∀ i j, x i = x j → i = j) :
    Function.Injective (fun i => (x i:P)) ∧ ∀ i j, (x i:P) ≠ -(x j:P) := by
  have val (i : I) : (x i:P).val = x i :=
    ZMod.val_natCast_of_lt (by have := short i; omega)
  constructor
  · intro i j e
    exact inj i j ((val i).symm.trans ((congrArg ZMod.val e).trans (val j)))
  · intro i j e
    have z : ((x i + x j : ℕ):P) = 0 := by rw [Nat.cast_add,e,neg_add_cancel]
    have := short i
    have := short j
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      ((ZMod.natCast_eq_zero_iff _ _).mp z)

def indices : Fin 4 → ℕ := ![3,5,7,9]
def labels (p : ℕ) (i : Fin 4) : ZMod p := indices i

theorem valid (big : 32 < p) (i : Fin 4) :
    labels p i ≠ 0 ∧ labels p i ≠ 1 ∧ labels p i ≠ -1 := by
  have h := (show ∀ i, 1 < indices i ∧ indices i ≤ 16 by decide) i
  have v : (labels p i).val = indices i := ZMod.val_natCast_of_lt (by omega)
  refine ⟨ZMod.val_pos.mp (by omega), ?_, ?_⟩
  · intro e
    have : Fact (1<p) := ⟨by omega⟩
    rw [e,ZMod.val_one] at v
    omega
  · intro e
    have z : ((indices i + 1:ℕ):P) = 0 := by
      rw [Nat.cast_add,Nat.cast_one,←show labels p i = (indices i:P) from rfl,e,neg_add_cancel]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      ((ZMod.natCast_eq_zero_iff _ _).mp z)

variable [Fact p.Prime] [Fact q.Prime] [Algebra (ZMod q) K]

def value (w : K) (i : P) : K := phase w i + (phase w i)⁻¹

theorem any [Fintype I] (hw : IsPrimitiveRoot w p) (ne : p ≠ q)
    (size : 2*orderOf ((q:P)^2) = p-1)
    (x : I → P) (inj : Function.Injective x) (op : ∀ i j, x i ≠ -x j)
    {c : K} (nz : c ≠ 0) : LinearIndependent Q (fun i => c * value w (x i)) :=
  VariableOrbitRankCertified.scale _ (VariableOrbitRankPhase.positive hw ne size x inj op) nz

theorem scaled (hw : IsPrimitiveRoot w p) (big : 32 < p) (ne : p ≠ q)
    (size : 2*orderOf ((q:P)^2) = p-1) {c : K} (nz : c ≠ 0) :
    LinearIndependent Q (fun i => c * value w (labels p i)) := by
  obtain ⟨inj,op⟩ := separated big indices (by decide) (by decide)
  exact any hw ne size (labels p) inj op nz

theorem half (hw : IsPrimitiveRoot w p) (big : 32 < p) (ne : p ≠ q)
    (degree : Odd (orderOf (q:P))) (size : 2*orderOf (q:P) = p-1)
    {c : K} (nz : c ≠ 0) : LinearIndependent Q (fun i => c * value w (labels p i)) :=
  scaled hw big ne (q:=q) (by rw [Nat.Coprime.orderOf_pow (Nat.coprime_two_right.mpr degree),size]) nz

#print axioms separated
#print axioms valid
#print axioms any
#print axioms scaled
#print axioms half

end
end Proofs.Beal.VariableOrbitRankAxis
