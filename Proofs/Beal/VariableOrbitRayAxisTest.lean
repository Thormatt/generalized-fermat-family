module

public import Proofs.Beal.VariableOrbitRayAxisRows
import Mathlib.Tactic

/-! # An exact integer criterion for the trace obstruction on the axis -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAxisTest
open Finset
open VariableOrbitRayAxisLaurent (short)
open VariableOrbitRayAxisOrbit (traced target)
open VariableOrbitRayAxisRows (row transform formula inversion)
open VariableOrbitRayOrbitSum (phase)
open VariableOrbitRayWildAxis (ray)
open VariableOrbitRayObstruction (Relations)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {p q r d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod q) K] {w : K}

theorem criterion (hw : IsPrimitiveRoot w p) (hr : short q r p)
    (deg : Module.finrank (ZMod q) K=d) :
    Relations (fun i : ZMod p => traced q w i) ↔
      ∀ b : ZMod p, (q:ℤ) ∣ row p r d (q:ZMod p) b := by
  subst d
  have n := hw.neZero'.out
  have : CharP K q := charP_of_injective_ringHom (algebraMap (ZMod q) K).injective q
  let f := row p r (Module.finrank (ZMod q) K) (q:ZMod p)
  constructor
  · intro rel b
    have z (u : ZMod p) : transform w f u=0 := by
      unfold f
      rw [formula hw hr]
      by_cases nu : u=0
      · simp [nu,traced,target,phase,ray]
      rw [rel _ nu,map_zero,mul_zero]
    have e := inversion hw f b
    simp only [z,zero_mul,sum_const_zero] at e
    exact (CharP.intCast_eq_zero_iff K q _).mp ((mul_eq_zero.mp e.symm).resolve_right n)
  · intro dvd u _
    have z (b : ZMod p) : (f b:K)=0 := (CharP.intCast_eq_zero_iff K q _).mpr (dvd b)
    have e := formula hw hr u
    change transform w f u = _ at e
    simp only [transform,z,zero_mul,sum_const_zero] at e
    exact (map_eq_zero_iff _ (algebraMap (ZMod q) K).injective).mp
      ((mul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr n))

theorem obstruction (hw : IsPrimitiveRoot w p) (hr : short q r p)
    (deg : Module.finrank (ZMod q) K=d) {b : ZMod p}
    (test : ¬ (q:ℤ) ∣ row p r d (q:ZMod p) b) :
    ¬Relations (fun i : ZMod p => traced q w i) :=
  fun h => test ((criterion hw hr deg).mp h b)

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem seven₂ : row 7 2 3 2 1 = 147 := by decide +kernel
theorem seven₄ : row 7 3 3 4 1 = 196 := by decide +kernel

theorem seven (hw : IsPrimitiveRoot w 7) (deg : Module.finrank (ZMod q) K=3)
    (cls : q%7=2 ∨ q%7=4) :
    ¬Relations (fun i : ZMod 7 => traced q w i) := by
  have two := hq.out.two_le
  have ne₇ : ¬q ∣ 7 := by rw [Nat.dvd_prime (by decide : Nat.Prime 7)];omega
  rcases cls with h|h
  · have e : (q:ZMod 7)=2 := by
      apply ZMod.val_injective
      rw [ZMod.val_natCast,h]
      decide
    apply obstruction hw (r:=2) (b:=1) (Or.inl (by simpa using e)) deg
    rw [e,seven₂]
    have f : ¬q ∣ 147 := by
      rw [show 147=3*7*7 by decide,hq.out.dvd_mul,hq.out.dvd_mul,
        Nat.dvd_prime (by decide : Nat.Prime 3)]
      omega
    exact_mod_cast f
  · have e : (q:ZMod 7)=4 := by
      apply ZMod.val_injective
      rw [ZMod.val_natCast,h]
      decide
    apply obstruction hw (r:=3) (b:=1) (Or.inr (e.trans (by decide))) deg
    rw [e,seven₄]
    have f : ¬q ∣ 196 := by
      rw [show 196=2*2*7*7 by decide,hq.out.dvd_mul,hq.out.dvd_mul,hq.out.dvd_mul,
        Nat.dvd_prime (by decide : Nat.Prime 2)]
      omega
    exact_mod_cast f

#print axioms seven
#print axioms criterion
#print axioms obstruction
#print axioms seven₂
#print axioms seven₄
end
end Proofs.Beal.VariableOrbitRayAxisTest
