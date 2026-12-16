module

public import Proofs.Beal.VariableOrbitCompositeFamily
import Mathlib.Tactic

/-! # Natural-number certificates for the conductor, weight and axis tests

The checker uses the literal order modulo p, one nonzero signed orbit
score and a weight table packed in base q. No bound on p is required.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepWide
open Finset
open VariableOrbitCompositeFamily (Common Tests)
open VariableOrbitJacobiAxisFold (mark score)
open VariableOrbitJacobiLinear (Certificate)
set_option maxHeartbeats 1250000

def period (p q d : ℕ) : Bool :=
  decide (0<d) && q^d%p == 1 &&
  VariableOrbitJacobiCheck.all (fun i => q^i%p != 1) (d-1)

def digit (q code i : ℕ) := code / q^i % q

def weights (p q code : ℕ) : Bool :=
  VariableOrbitJacobiCheck.all (VariableOrbitJacobiLinear.check p q (p-1) (digit q code)) (p-1)

def squares (p d y : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => squares p d y a n + if y^d%p=(a n)^d%p then n^2 else 0

def minus (p t : ℕ) := p-t%p

def active (p q d y : ℕ) : Bool :=
  squares p d y (minus p) q % q != squares p d y id q % q

def check (p q d y code : ℕ) : Bool :=
  period p q d && active p q d y && weights p q code

noncomputable section

variable {p q d y code : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

omit hq in
theorem order (ok : period p q d) : orderOf (q:ZMod p)=d := by
  rw [period,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  have e (t : ℕ) : (q:ZMod p)^t=1 ↔ q^t%p=1 := by
    rw [←(ZMod.val_injective p).eq_iff,←Nat.cast_pow,ZMod.val_natCast,ZMod.val_one]
  apply (orderOf_eq_iff ok.1.1).mpr
  refine ⟨(e d).mpr ok.1.2,?_⟩
  intro t lt pos eq
  have a := VariableOrbitJacobiCheck.one (n:=d-1) ok.2 pos (Nat.le_sub_one_of_lt lt)
  exact (bne_iff_ne.mp a) ((e t).mp eq)

omit hq in
theorem table (ok : weights p q code) :
    Certificate q (-1:(ZMod p)ˣ) (digit q code) := by
  apply VariableOrbitJacobiLinear.sound
  rw [Units.val_neg,Units.val_one,ZMod.val_neg_of_ne_zero _,ZMod.val_one]
  exact ok

theorem moment (d y : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    (squares p d y a n:ZMod q) =
      ∑ t ∈ range n, (t:ZMod q)^2*mark q d (a t:ZMod p) y := by
  induction n with
  | zero => simp [squares]
  | succ n ih =>
    have e : (y:ZMod p)^d=(a n:ZMod p)^d ↔ y^d%p=(a n)^d%p := by
      rw [←(ZMod.val_injective p).eq_iff,←Nat.cast_pow,←Nat.cast_pow,
        ZMod.val_natCast,ZMod.val_natCast]
    rw [squares,Nat.cast_add,ih,sum_range_succ,mark]
    by_cases h : y^d%p=(a n)^d%p <;> simp [e,h]

omit hq in
theorem opposite (p : ℕ) [hp : Fact p.Prime] (t : ℕ) : (minus p t:ZMod p) = -(t:ZMod p) := by
  rw [minus,Nat.cast_sub (Nat.mod_lt _ hp.out.pos).le,ZMod.natCast_self,zero_sub,
    ZMod.natCast_mod]

theorem axis (ok : active p q d y) : score q d (y:ZMod p) ≠ 0 := by
  rw [active,bne_iff_ne] at ok
  intro gone
  apply ok
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [moment,moment]
  simp only [opposite,id_eq]
  simpa only [score,mul_sub,sum_sub_distrib,sub_eq_zero] using gone

theorem tests (h : Common p q) (d y code : ℕ) (ok : check p q d y code) : Tests p q := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨h,⟨_,table ok.2⟩,⟨y,?_⟩⟩
  rw [order ok.1.1]
  exact axis ok.1.2

#print axioms order
#print axioms table
#print axioms axis
#print axioms tests

end
end Proofs.Beal.VariableOrbitSweepWide
