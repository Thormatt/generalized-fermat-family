module

public import Proofs.Beal.VariableOrbitCompositeGlobal
import Mathlib.Tactic

/-! # Projecting the Jacobi sum with the involution on the q-component -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeProjection
open Finset
open VariableOrbitCompositeMixed (lower)
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : p≠q)
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ
local notation "W" => (ZMod (p*q))ˣ

def crt : ZMod (p*q) ≃+* P × Q :=
  ZMod.chineseRemainder ((Nat.coprime_primes hp.out hq.out).mpr h)

def pair : U × V ≃* W :=
  ((Units.mapEquiv (crt h).toMulEquiv).trans MulEquiv.prodUnits).symm

theorem val (u : U) (v : V) :
    (pair h (u,v):ZMod (p*q))=(crt h).symm ((u:P),(v:Q)) := rfl

theorem spec (u : U) (v : V) :
    ((pair h (u,v)).val.val:P)=(u:P) ∧ ((pair h (u,v)).val.val:Q)=(v:Q) := by
  have e : crt h ((pair h (u,v)).val.val:ZMod (p*q))=((u:P),(v:Q)) := by
    rw [ZMod.natCast_zmod_val,val,(crt h).apply_symm_apply]
  rw [map_natCast] at e
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem neg : pair h (-1,-1)= -1 := by
  apply Units.ext
  rw [val,Units.val_neg,Units.val_neg,Units.val_neg,Units.val_one,Units.val_one,Units.val_one]
  change (crt h).symm (-1) = -1
  rw [map_neg,map_one]

theorem nontrivial (large : 2<p) : pair h (1,-1) ≠ -1 := by
  intro e
  have x := congrArg Prod.fst ((pair h).injective (e.trans (neg h).symm))
  change (1:U)= -1 at x
  have y := congrArg (fun v : U => (v:P)) x
  simp only [Units.val_one,Units.val_neg] at y
  have z := add_neg_cancel (1:P)
  rw [←y,one_add_one_eq_two,←Nat.cast_two] at z
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) large ((ZMod.natCast_eq_zero_iff _ _).mp z)

def row (t : ℕ) (u : U) : ℕ :=
  ∑ v : V, if pair h (u,v) ∈ lower (pair h (1,-1)) then (((v⁻¹:V):Q)^t).val else 0

variable {a t : ℕ} {g : (ZMod q)ˣ} {G : Type*} [CommGroup G] (f : (ZMod (p*q))ˣ → G)

theorem expand (hg : IsPrimitiveRoot g.val (q-1)) (ha : (a:Q)=(g:Q)^t)
    (kill : ∀ u : U, f (pair h (u,1))^q=1)
    (eig : ∀ j : W, f (j*pair h (1,g))=f j^a) (u : U) (v : V) :
    f (pair h (u,v))=f (pair h (u,1))^((v:Q)^t).val := by
  have e (n : ℕ) : f (pair h (u,g^n))=f (pair h (u,1))^(a^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (u,g^(n+1))=(u,g^n)*(1,g) from Prod.ext (mul_one _).symm (pow_succ g n),
        map_mul,eig,ih,←pow_mul,pow_succ]
  let _ : NeZero (q-1) := ⟨(Nat.sub_pos_of_lt hq.out.one_lt).ne'⟩
  obtain ⟨n,_,hv⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one v.ne_zero)
  have ev : g^n=v := Units.ext (by rw [Units.val_pow_eq_pow_val,hv])
  rw [←ev,e]
  apply pow_eq_pow_of_modEq _ (kill u)
  rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,Nat.cast_pow,ha,
    Units.val_pow_eq_pow_val,pow_right_comm]

theorem project (hg : IsPrimitiveRoot g.val (q-1)) (ha : (a:Q)=(g:Q)^t)
    (kill : ∀ u : U, f (pair h (u,1))^q=1)
    (eig : ∀ j : W, f (j*pair h (1,g))=f j^a)
    (mixed : ∀ b : U, ∏ i ∈ lower (pair h (1,-1)), f (pair h (b,1)*i⁻¹)=1) (b : U) :
    ∏ u : U, f (pair h (b*u⁻¹,1)) ^ row h t u=1 := by
  rw [←mixed b,←Fintype.prod_ite_mem (lower (pair h (1,-1)))]
  rw [←Equiv.prod_comp (pair h).toEquiv,Fintype.prod_prod_type]
  refine prod_congr rfl fun u _ => ?_
  rw [row,←prod_pow_eq_pow_sum]
  refine prod_congr rfl fun v _ => ?_
  change _ = if pair h (u,v) ∈ lower (pair h (1,-1)) then
    f (pair h (b,1)*(pair h (u,v))⁻¹) else 1
  split
  · rw [←map_inv,←map_mul,show (b,(1:V))*(u,v)⁻¹=(b*u⁻¹,v⁻¹) from Prod.ext rfl (one_mul _),
      expand h f hg ha kill eig (b*u⁻¹) v⁻¹]
  · rw [pow_zero]

#print axioms spec
#print axioms neg
#print axioms nontrivial
#print axioms expand
#print axioms project
end
end Proofs.Beal.VariableOrbitCompositeProjection
