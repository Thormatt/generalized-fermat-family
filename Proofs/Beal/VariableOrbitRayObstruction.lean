module

public import Proofs.Beal.VariableOrbitRayInjective
public import Proofs.Beal.VariableOrbitRayAxis
import Mathlib.Tactic

/-! # A weighted relation cannot contain the split tangent -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayObstruction
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
open VariableOrbitRayFourier
open VariableOrbitRayReduced (table)
open MonoidAlgebra
variable {w : ZMod q} (hw : IsPrimitiveRoot w p)
open VariableOrbitRayInjective (fourier square injective)
open VariableOrbitRayAxis (ray)

/-- The term indexed by zero drops out. -/
def Relations (v : P → Q) : Prop :=
  ∀ b : P, b≠0 → ∑ i : P, residue q i*v (b*i)=0

theorem centered {v : P → Q} (h : Relations v) (b : P) (nb : b≠0) :
    ∑ i : P, oddPart q i*v (b*i)=0 := by
  simp only [oddPart,sub_mul,sum_sub_distrib]
  rw [h b nb,← Equiv.sum_comp (Equiv.neg P) (fun x => residue q (-x)*v (b*x))]
  simp only [Equiv.neg_apply,neg_neg,mul_neg,←neg_mul]
  rw [h (-b) (neg_ne_zero.mpr nb),sub_self]

theorem odd_ne (large : 2<p) (lt : p<q) : oddPart q (1:P)≠0 := by
  intro eq
  have a : ((1:P).val:Q)=((-1:P).val:Q) := sub_eq_zero.mp eq
  have val := congrArg ZMod.val a
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ((1:P).val_lt.trans lt),
    Nat.mod_eq_of_lt ((-1:P).val_lt.trans lt)] at val
  have e : (1:P)= -1 := ZMod.val_injective p val
  have t : (2:P)=0 := by rw [show (2:P)=1+1 by norm_num,←neg_eq_iff_add_eq_zero]; exact e.symm
  exact (Nat.not_le.mpr large) (Nat.le_of_dvd (by decide : 0<2)
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using t)))

theorem odd_sum : (∑ i : P, oddPart q i)=0 := by
  simp only [oddPart,sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.neg P) (residue q)).symm

include hw in
theorem row (u : P) :
    ∑ i : P, oddPart q i * phase w (u*i) = -(p:Q)*ray (phase w u) := by
  by_cases hz : u=0
  · simp [hz,phase,ray,odd_sum]
  simp only [VariableOrbitRayFourier.mul hw.pow_eq_one u]
  exact odd_transform (primitive hw hz)

include hw in
theorem obstruction (large : 2<p) (lt : p<q) :
    ¬Relations (fun i : P => ray (phase w i)) := by
  intro h
  let x := table (p:=p) (oddPart q)
  have nil : x*x=0 := by
    apply injective hw lt
    intro b
    rw [show x=table (p:=p) (oddPart q) from rfl,square]
    simp_rw [row hw]
    by_cases nb : b=0
    · simp [nb,phase,ray]
    simp_rw [mul_left_comm _ (-(p:Q)),←mul_sum]
    rw [centered h b nb,mul_zero]
  exact odd_ne large lt (VariableOrbitRayReduced.reduced lt (oddPart q) nil 1)

include hw in
theorem excludes (large : 2<p) (lt : p<q) (v : P → Q) (rel : Relations v)
    {a : Q} (nz : a≠0) (eq : ∀ i : P, i≠0 → v i=a*ray (phase w i)) : False := by
  apply obstruction hw large lt
  intro b nb
  apply mul_left_cancel₀ nz
  rw [mul_zero,←rel b nb,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases ni : i=0
  · simp [ni,residue]
  rw [eq _ (mul_ne_zero nb ni),mul_left_comm]

#print axioms obstruction
#print axioms excludes

end
end Proofs.Beal.VariableOrbitRayObstruction
