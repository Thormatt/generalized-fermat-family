module

public import Proofs.Beal.VariableOrbitCMBlock
public import Proofs.Beal.VariableOrbitCMLine
import Mathlib.Tactic

/-! # The two signs and the conductor-p relation of a CM null vector -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomNull
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

open Finset
open VariableAwayFields (Range exponent residue_square)
open VariableOrbitCMKernel (kernel fold delta x)
open VariableOrbitCMProjection (H)
open VariableOrbitCMFloor (t)
open VariableOrbitCMPure (s)
open VariableOrbitCMLine (space)

section General
variable {N q : ℕ} [NeZero N]
local notation "U" => (ZMod N)ˣ

def lower (k : U) (x : ZMod N) : Bool :=
  decide (x.val + ((k:ZMod N)*x).val < N)

def weight (v : U → ZMod q) (x : ZMod N) : ℕ :=
  if h : x.val.Coprime N then (v (ZMod.unitOfCoprime x.val h)).val else 0

omit [NeZero N] in
theorem cop (v : U → ZMod q) (x : ZMod N) (hw : weight v x ≠ 0) : x.val.Coprime N := by
  by_contra h
  exact hw (by simp [weight,h])

theorem on_unit (v : U → ZMod q) (u : U) : weight v u = (v u).val := by
  have h := ZMod.val_coe_unit_coprime u
  have eq : ZMod.unitOfCoprime u.val.val h = u := Units.ext (ZMod.natCast_zmod_val _)
  simp only [weight,dite_eq_left h,eq]

def act (v : U → ZMod q) (f : U → ℤ) (a : U) : ZMod q :=
  ∑ u : U, (f u : ZMod q) * v (a*u)

theorem move (v : U → ZMod q) (f : U → ℤ) (a b : U) :
    act v (fun u => f (b*u)) a = act v f (a/b) :=
  Fintype.sum_bijective (fun u => b*u) (Group.mulLeft_bijective b) _ _
    (fun u => by rw [←mul_assoc,div_mul_cancel])

theorem at_one (v : U → ZMod q) (a : U) : act v delta a = v a := by
  simp [act,delta,ite_mul]

end General

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (h : Range p q) (large : 2<q)
local notation "U" => (ZMod (p*q))ˣ
local notation "θ" => exponent h
local notation "F" => ZMod q
variable {v : (ZMod (p*q))ˣ → ZMod q} (hv : v ∈ space q (kernel h))

include large in
theorem two : (2 : F) ≠ 0 := by
  rw [← Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) large

private theorem action (f : U → ℤ) (a : U) :
    act v (fold h f) a =
      act v f a - act v f (-a) + (act v f (-(a*θ)) - act v f (a*θ)) := by
  have sq : θ * θ = 1 := Units.ext (residue_square h)
  have inv : θ⁻¹ = θ := inv_eq_of_mul_eq_one_right sq
  have neg : act v (fun u => f (-u)) a = act v f (-a) := by
    simpa only [neg_one_mul,div_eq_mul_inv,inv_neg,inv_one,mul_neg,mul_one] using
      move v f a (-1)
  have eq : act v (fold h f) a =
      act v f a - act v (fun u => f (-u)) a +
        (act v (fun u => f (-θ*u)) a - act v (fun u => f (θ*u)) a) := by
    simp only [act,VariableOrbitCMKernel.fold,Int.cast_add,Int.cast_sub,add_mul,sub_mul,sum_add_distrib,
      sum_sub_distrib]
  rw [eq,neg,move,move,div_eq_mul_inv,div_eq_mul_inv,inv_neg,inv,mul_neg]

include hv in
private theorem expand (a : U) :
    4 * v a + (act v (x p q) a - v a - (act v (x p q) (-a) - v (-a)) +
      (act v (x p q) (-(a*θ)) - v (-(a*θ)) - (act v (x p q) (a*θ) - v (a*θ)))) = 0 := by
  let f := fun u : U => x p q u - delta u
  have vf (i : U) : act v f i = act v (x p q) i - v i := by
    rw [←at_one v i]
    simp only [act,f,Int.cast_sub,sub_mul,sum_sub_distrib]
  have e : 4 * v a + act v (fold h f) a = 0 := by
    have hn : act v (kernel h) a = 0 := (VariableOrbitCMLine.mem _ _).mp hv a
    rw [←at_one v a]
    simpa only [act,kernel,f,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
      add_mul,mul_assoc,sum_add_distrib,←mul_sum] using hn
  rwa [action,vf,vf,vf,vf] at e

include large hv

theorem signs (a : U) : v (-a) = -v a ∧ v (a*θ) = -v a := by
  have four : (4:F) ≠ 0 := by
    rw [show (4:F) = 2*2 by norm_num]
    exact mul_ne_zero (two large) (two large)
  have na := expand h hv (-a)
  have th := expand h hv (a*θ)
  have sq : θ * θ = 1 := Units.ext (residue_square h)
  simp only [neg_neg,neg_mul] at na
  simp only [mul_assoc,sq,mul_one] at th
  constructor
  · apply mul_left_cancel₀ four
    linear_combination na + expand h hv a
  · apply mul_left_cancel₀ four
    linear_combination th + expand h hv a

theorem at_x (a : U) : act v (x p q) a = 0 := by
  have neg (b : U) : act v (x p q) (-b) = -act v (x p q) b := by
    simp only [act,neg_mul,fun i => (signs h large hv i).1,mul_neg,sum_neg_distrib]
  have th : act v (x p q) (a*θ) = -act v (x p q) a := by
    unfold act
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro u _
    rw [mul_right_comm a, (signs h large hv (a*u)).2, mul_neg]
  have eq := expand h hv a
  rw [neg,neg,th,(signs h large hv a).1,(signs h large hv (a*θ)).1,
    (signs h large hv a).2] at eq
  have four : (4:F) ≠ 0 := by
    rw [show (4:F) = 2*2 by norm_num]
    exact mul_ne_zero (two large) (two large)
  apply mul_left_cancel₀ four
  linear_combination eq

omit large hv in
include h in
private theorem average (u : U) :
    (∑ b : H p q, x p q (u / b.val)) = ((q:ℤ)-1) * s p u := by
  have tr (b : H p q) : (∑ c : H p q, t q (u / b.val / c.val)) =
      ∑ c : H p q, t q (u / c.val) :=
    Fintype.sum_bijective _ (Group.mulLeft_bijective b) _ _
      (fun c => by rw [div_div,Subgroup.coe_mul])
  have ss (b : H p q) : s p (u/b.val) = s p u := by
    have eq : ((u/b.val:U).val.val:ZMod p) = ((u:ZMod (p*q)).val:ZMod p) := by
      have e := congrArg Units.val (show ZMod.unitsMap (dvd_mul_right p q) (u/b.val) =
          ZMod.unitsMap (dvd_mul_right p q) u by
        rw [map_div,show ZMod.unitsMap (dvd_mul_right p q) b.val = 1 from b.property,div_one])
      rwa [ZMod.unitsMap_val,ZMod.unitsMap_val,ZMod.cast_eq_val,ZMod.cast_eq_val] at e
    simpa only [s,ZMod.val_natCast] using congrArg (fun z => (ZMod.val z : ℤ)) eq
  simp only [x,tr,ss,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,
    nsmul_eq_mul,←Nat.card_eq_fintype_card,VariableOrbitCMPure.size h,
    Nat.cast_sub hq.out.one_le,Nat.cast_one]
  ring

theorem at_s (a : U) : act v (s p) a = 0 := by
  have eq : act v (fun u => ∑ b : H p q, x p q (u/b.val)) a = 0 := by
    simp only [act,Int.cast_sum,sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro b _
    have e := move v (x p q) a b.val⁻¹
    rw [at_x h large hv] at e
    simpa only [act,div_eq_mul_inv,mul_comm b.val⁻¹] using e
  simp_rw [average h] at eq
  simpa only [act,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_one,ZMod.natCast_self,
    zero_sub,one_mul,neg_mul,sum_neg_distrib,neg_eq_zero] using eq

#print axioms signs
#print axioms at_x
#print axioms at_s

end
end Proofs.Beal.VariableOrbitRoomNull
