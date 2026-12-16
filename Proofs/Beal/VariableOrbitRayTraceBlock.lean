module

public import Proofs.Beal.VariableOrbitRayTraceMotion
public import Proofs.Beal.VariableOrbitRayOddInfinity
public import Proofs.Beal.VariableOrbitRayBlock
public import Proofs.Beal.VariableOrbitSumMotion
import Mathlib.Tactic

/-! # Rule out a final offset using weighted relations on full Frobenius traversals -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceBlock
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization VariableCusp VariableWitt VariableAmbient
open VariableOrbitLastPreimage (offset)
open VariableOrbitSumFrobenius (increment)
variable {q : ℕ} [Fact q.Prime]
    {M : Type*} [Field M] [Finite M] [CharP M q]
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod q) K] (i : K →+* M)
local notation "φ" => VariableOrbitWittInclude.ext q (iterateFrobenius M q (Module.finrank (ZMod q) K))
local notation "Dg" => Reads q (ρ q M) (incl q M)
local notation "Q" => ZMod q
open NumberField VariableOrbitSumMotion
open VariableOrbitRayObstruction (Relations)
open VariableOrbitRayBlock (extend remove)
open VariableOrbitRayOrbitSum (traced)
open VariableOrbitLastBlock (Blocked)
variable {p : ℕ} [Fact p.Prime] {w : K}
local notation "P" => ZMod p
local notation "I" => (ZMod p)ˣ
local notation "KM" => T q M
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
    {L : Type} [Field L] [NumberField L] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
    {β : E} {c : PowerClasses q E}

set_option maxHeartbeats 3000000 in
theorem against (odd : Odd q) (v : P → Q) (fail : ¬Relations v)
    {places : (ZMod p)ˣ → (k →+* T q M)}
    (D : VariableOrbitSumMotion.Data (k:=k) (K:=fun _ : I => KM) L β c places) (h : I → ℕ)
    (move : ∀ j y, φ ((D.f j) y)=D.f j ((D.τ^h j) y))
    (b : I → KM) (nb : ∀ j, b j≠0)
    (pos : ∀ j, D.f j (algebraMap E L β)=b j)
    (t a : I → PowerClasses q KM) (n : ℕ)
    (fix : ∀ j, powerMap q φ (t j)=t j)
    (u : Q) (hu : u≠0)
    (read : ∀ j, ∃ s x : M, Dg (value D j) s ∧ Dg (a j) x ∧ s≠0 ∧
      x^(Nat.card K)-x= -s*i (algebraMap Q K (u*v (j:P))))
    (rel : Relations (extend q h)) :
    VariableOrbitLastBlock.Blocked (k:=k) (K:=fun _ : I => KM) q β places b t (fun j => offset n true (a j)) c := by
  refine VariableOrbitSumMotion.blocked D (fun _ => φ) h move b t (fun j => offset n true (a j)) nb ?_
  rintro ⟨m,hm,eq⟩
  have nz := VariableOrbitRayMotion.nz n hm hu
  apply fail
  intro B nB
  apply mul_left_cancel₀ nz
  rw [mul_zero,←rel B nB,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases nZ : z=0
  · simp [nZ,VariableOrbitRayFourier.residue]
  rw [mul_left_comm]
  congr 1
  symm
  let r := B*z
  have nr : r≠0 := mul_ne_zero nB nZ
  change extend q h r = _
  rw [extend,dite_eq_right nr]
  let j : I := Units.mk0 r nr
  obtain ⟨l,el⟩ := eq j
  have un : drift (K:=fun _ : I => KM) (fun _ => φ) t j=1 := by
    simp only [drift,increment,fix,div_self']
  have orient : oriented D b (fun j => offset n true (a j)) j = offset n true (a j) :=
    ite_eq_left (pos j)
  have e : (value D j ^ h j)^m=increment (powerMap q φ) (offset n true (a j)) :=
    (remove el un).trans (congrArg (fun x : PowerClasses q (T q M) => powerMap q φ x / x) orient)
  obtain ⟨s,x,hd,ha,hs,dx⟩ := read j
  exact VariableOrbitRayTraceMotion.forced i odd (h:=h j) (k:=n) hm hd ha hs dx e

set_option maxHeartbeats 3000000 in
theorem rule_out (odd : Odd q) (hw : IsPrimitiveRoot w p) (large : 2<p) (lt : p<q)
    (oddDeg : Odd (Module.finrank (ZMod q) K)) (short : Module.finrank (ZMod q) K<q)
    {places : (ZMod p)ˣ → (k →+* T q M)}
    (D : VariableOrbitSumMotion.Data (k:=k) (K:=fun _ : I => KM) L β c places) (h : I → ℕ)
    (move : ∀ j y, φ ((D.f j) y)=D.f j ((D.τ^h j) y))
    (b : I → KM) (nb : ∀ j, b j≠0)
    (pos : ∀ j, D.f j (algebraMap E L β)=b j)
    (t a : I → PowerClasses q KM) (n : ℕ)
    (fix : ∀ j, powerMap q φ (t j)=t j)
    (u : Q) (hu : u≠0)
    (read : ∀ j, ∃ s x : M, Dg (value D j) s ∧ Dg (a j) x ∧ s≠0 ∧
      x^(Nat.card K)-x= -s*i (algebraMap Q K (u*traced q w (j:P))))
    (rel : Relations (extend q h)) :
    VariableOrbitLastBlock.Blocked (k:=k) (K:=fun _ : I => KM) q β places b t (fun j => offset n true (a j)) c := by
  exact against i odd _ (VariableOrbitRayOddInfinity.obstruction hw large lt oddDeg short)
    D h move b nb pos t a n fix u hu read rel

#print axioms against
#print axioms rule_out
end
end Proofs.Beal.VariableOrbitRayTraceBlock
