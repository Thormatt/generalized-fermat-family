module

public import Proofs.Beal.VariableOrbitCMGroupDet
public import Proofs.Beal.VariableOrbitCMSelection
import Mathlib.Tactic

/-! # An integral matrix isolating the selected character product -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMProjection
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open Finset
open VariableAwayFields (Range exponent residue residue_square)
open VariableOrbitZeta (Character)
open VariableOrbitCMSelection (selected)
open VariableOrbitCMGroupDet (Acts eig conv convolution scalar)
open scoped Classical

section General
variable {N : ℕ} [NeZero N]
local notation "U" => (ZMod N)ˣ

def translate (a : U) := conv (fun u => if u=a then 1 else 0)

theorem movement (a : U) : Acts (translate a) (fun χ => χ (a:ZMod N)) := by
  have he : eig (fun u : U => if u=a then 1 else 0) = (fun χ => χ (a:ZMod N)) := by
    funext χ
    simp [eig,ite_mul]
  rw [← he]
  exact convolution _

def indicator (G : Subgroup U) [DecidablePred (· ∈ G)] := conv (fun u => if u ∈ G then 1 else 0)

theorem average (G : Subgroup U) [DecidablePred (· ∈ G)] :
    Acts (indicator G) (fun χ => ∑ u : G, χ (u.val : ZMod N)) := by
  have he : eig (fun u : U => if u ∈ G then 1 else 0) =
      (fun χ => ∑ u : G, χ (u.val : ZMod N)) := by
    funext χ
    simp only [eig,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul,← sum_filter]
    exact sum_subtype (p:=fun u : U => u ∈ G) (univ.filter (· ∈ G))
      (fun _ => by simp) (fun u : U => χ (u:ZMod N))
  rw [← he]
  exact convolution _

end General

abbrev H (p q : ℕ) := (ZMod.unitsMap (dvd_mul_right p q)).ker

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)
local notation "U" => (ZMod (p*q))ˣ

def A : Matrix U U ℤ :=
  (1 + translate (-exponent h)) * (1 - translate (-1))

def X (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (t s : (ZMod (p*q))ˣ → ℤ) :=
  (Matrix.diagonal (fun _ => (q:ℤ)-1) - indicator (H p q)) * conv t + conv s

def matrix (t s : U → ℤ) :=
  A h * X p q t s + (Matrix.diagonal (fun _ => (4:ℤ)) - A h)

theorem projection :
    Acts (A h) (fun χ => if χ ∈ selected h then 4 else 0) := by
  have one : Acts (N:=p*q) 1 (fun _ => 1) := by
    simpa only [Matrix.diagonal_one,Int.cast_one] using (scalar (N:=p*q) 1)
  have he : (fun χ : Character (p*q) => (1 + χ (-residue h)) * (1 - χ (-1))) =
      fun χ => if χ ∈ selected h then 4 else 0 := by
    funext χ
    have sign : χ (-residue h) = 1 ∨ χ (-residue h) = -1 := by
      apply sq_eq_one_iff.mp
      rw [← map_pow, neg_sq, sq, residue_square h, map_one]
    have parity : χ (-1) = 1 ∨ χ (-1) = -1 := DirichletCharacter.even_or_odd χ
    simp only [VariableOrbitCMSelection.mem]
    rcases sign with hx|hx <;> rcases parity with hy|hy <;> norm_num [hx,hy]
  rw [← he]
  exact (one.add (movement (-exponent h))).mul (one.sub (movement (-1)))

theorem weighted (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (t s : (ZMod (p*q))ˣ → ℤ) :
    Acts (X p q t s) (fun χ =>
      (((q:ℂ)-1) - ∑ u : H p q, χ (u.val:ZMod (p*q))) * eig t χ + eig s χ) := by
  have ht := (((scalar ((q:ℤ)-1)).sub (average (H p q))).mul (convolution t)).add (convolution s)
  simpa only [X,Int.cast_sub,Int.cast_natCast,Int.cast_one] using ht

theorem det (t s : U → ℤ) :
    ((matrix h t s).det:ℂ) =
      (4:ℂ)^((p*q).totient) * ∏ χ ∈ selected h,
        ((((q:ℂ)-1) - ∑ u : H p q, χ (u.val:ZMod (p*q))) * eig t χ + eig s χ) := by
  let f (χ : Character (p*q)) :=
    (((q:ℂ)-1) - ∑ u : H p q, χ (u.val:ZMod (p*q))) * eig t χ + eig s χ
  have hpj := projection h
  have act : Acts (matrix h t s) (fun χ => 4 * (if χ ∈ selected h then f χ else 1)) := by
    have hr := (hpj.mul (weighted p q t s)).add ((scalar 4).sub hpj)
    have he : (fun χ : Character (p*q) => (if χ ∈ selected h then (4:ℂ) else 0) * f χ +
          (((4:ℤ):ℂ) - (if χ ∈ selected h then 4 else 0))) =
        (fun χ => 4 * (if χ ∈ selected h then f χ else 1)) := by
      funext χ
      by_cases hx : χ ∈ selected h <;> norm_num [hx]
    rw [← he]
    exact hr
  rw [act.det,prod_mul_distrib,Fintype.prod_ite_mem,prod_const,card_univ,
    ← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]


#print axioms projection
#print axioms weighted
#print axioms det

end
end Proofs.Beal.VariableOrbitCMProjection
