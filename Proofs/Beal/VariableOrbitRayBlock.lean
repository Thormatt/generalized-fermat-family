module

public import Proofs.Beal.VariableOrbitRayMotion
public import Proofs.Beal.VariableOrbitSumMotion
import Mathlib.Tactic

/-! # Rule out a final offset using the weighted Frobenius relations -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayBlock
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization VariableCusp VariableWitt VariableAmbient
open VariableOrbitLastPreimage (offset)
open VariableOrbitSumFrobenius (increment)
variable {q : ℕ} [Fact q.Prime]
    {M : Type*} [Field M] [Finite M] [CharP M q] (i : ZMod q →+* M)
local notation "φ" => VariableOrbitWittInclude.ext q (frobenius M q)
local notation "Dg" => Reads q (ρ q M) (incl q M)
local notation "Q" => ZMod q
open NumberField VariableOrbitSumMotion
open VariableOrbitRayObstruction (Relations excludes)
open VariableOrbitRayFourier (phase)
open VariableOrbitRayAxis (ray)
open VariableOrbitLastBlock (Blocked)
variable {p : ℕ} [Fact p.Prime] {w : ZMod q}
local notation "P" => ZMod p
local notation "I" => (ZMod p)ˣ
local notation "KM" => T q M
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
    {L : Type} [Field L] [NumberField L] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
    {β : E} {c : PowerClasses q E}

def extend (q : ℕ) (h : I → ℕ) (j : P) : ZMod q :=
  if hj : j=0 then 0 else (h (Units.mk0 j hj):ZMod q)

theorem remove {G : Type*} [CommGroup G] {x y t : G} {r : ℤ}
    (e : x=y*t^r) (one : t=1) : x=y := by rw [e,one,one_zpow,mul_one]

set_option maxHeartbeats 3000000 in
theorem rule_out (odd : Odd q) (hw : IsPrimitiveRoot w p) (large : 2<p) (lt : p<q)
    {places : (ZMod p)ˣ → (k →+* T q M)}
    (D : VariableOrbitSumMotion.Data (k:=k) (K:=fun _ : I => KM) L β c places) (h : I → ℕ)
    (move : ∀ j y, φ ((D.f j) y)=D.f j ((D.τ^h j) y))
    (b : I → KM) (nb : ∀ j, b j≠0)
    (pos : ∀ j, D.f j (algebraMap E L β)=b j)
    (t a : I → PowerClasses q KM) (n : ℕ)
    (fix : ∀ j, powerMap q φ (t j)=t j)
    (u : Q) (hu : u≠0)
    (read : ∀ j, ∃ s x : M, Dg (value D j) s ∧ Dg (a j) x ∧ s≠0 ∧
      x^q-x= -s*i (u*ray (phase w (j:P))))
    (rel : Relations (extend q h)) :
    VariableOrbitLastBlock.Blocked (k:=k) (K:=fun _ : I => KM) q β places b t (fun j => offset n true (a j)) c := by
  refine VariableOrbitSumMotion.blocked D (fun _ => φ) h move b t (fun j => offset n true (a j)) nb ?_
  rintro ⟨m,hm,eq⟩
  apply excludes hw large lt _ rel (VariableOrbitRayMotion.nz n hm hu)
  intro r nr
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
  exact VariableOrbitRayMotion.forced i odd (h:=h j) (k:=n) hm hd ha hs dx e

#print axioms Proofs.Beal.VariableOrbitRayBlock.rule_out

end
end Proofs.Beal.VariableOrbitRayBlock
