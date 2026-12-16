module

public import Proofs.Beal.VariableOrbitRankTame
import Mathlib.Tactic

/-! # The character of a divided lift has the inverse tame weight and vanishes locally -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankWeight
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableOrbitRankFiltration (F W)
variable {q i n m : ℕ} {G J L C A U : Type*}
  [CommGroup G] [CommGroup J] [CommGroup L] [CommGroup C] [CommGroup A] [CommGroup U]
set_option maxHeartbeats 1700000
open VariableSplitThirdChain (D D_apply D_rotate)
variable {b : ℕ} (ρ σ : J →* J) (χ : J →* U)

variable {H : Type*} [CommGroup H] [hq : Fact q.Prime]

theorem separate {x : H} {a c : ℕ} (tors : x^q=1) (eqn : x^a=x^c)
    (diff : (a:ZMod q) ≠ (c:ZMod q)) : x=1 := by
  by_contra live
  have ord : orderOf x=q := orderOf_eq_prime tors live
  have m := pow_eq_pow_iff_modEq.mp eqn
  rw [ord] at m
  exact diff ((ZMod.natCast_eq_natCast_iff _ _ q).mpr m)

theorem distinct (gen : orderOf (b:ZMod q)=q-1) {i j : ℕ}
    (pos : 0 < i) (hi : i≤q-1) (pj : 0<j) (hj : j≤q-1) (ne : i≠j) :
    ((b^i:ℕ):ZMod q) ≠ ((b^j:ℕ):ZMod q) := by
  push_cast
  intro eqn
  have ord : IsOfFinOrder (b:ZMod q) := orderOf_pos_iff.mp (by rw [gen]; exact Nat.sub_pos_of_lt hq.out.one_lt)
  have h := ord.pow_eq_pow_iff_modEq.mp eqn
  rw [gen] at h
  rcases lt_or_gt_of_ne ne with a|a
  · have le := Nat.le_of_dvd (by omega : 0<j-i) ((Nat.modEq_iff_dvd' a.le).mp h)
    omega
  have le := Nat.le_of_dvd (by omega : 0 < i-j) ((Nat.modEq_iff_dvd' a.le).mp h.symm)
  omega

theorem eigen (cop : b.Coprime q) (T : U →* U) (ann : ∀ u : U, u^q=1)
    {u : U} (hi : i<q-1) (eig : T u ^ (b^i) = u) :
    T u = u ^ (b^(q-1-i)) := by
  have e := Nat.ModEq.pow_card_sub_one_eq_one hq.out cop
  calc
    _ = (T u) ^ (b^(q-1)) := by rw [pow_eq_pow_of_modEq e (ann _),pow_one]
    _ = _ := by rw [←Nat.add_sub_of_le hi.le,pow_add,pow_mul,eig,Nat.add_sub_cancel_left]

omit hq in
theorem loc_div (D₀ : L →* L) (inj : Function.Injective D₀)
    (img : ∀ y, ∃ t, D₀^[n] t=y^q)
    (ι : J →* L) (comm : ∀ z, ι (D ρ z)=D₀ (ι z))
    (hi : i<n) (z : J) (y : L) (h : ι ((D ρ)^[i] z) = y^q) :
    ∃ w, ι z = D₀ w := by
  obtain ⟨t,e⟩ := img y
  have a : Function.Semiconj ι (D ρ) D₀ := comm
  rw [a.iterate_right i z,←e] at h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
  rw [hk,show i.succ+k=i+(k+1) by omega,Function.iterate_add_apply,
    Function.iterate_succ_apply' D₀ k] at h
  exact ⟨_,inj.iterate i h⟩

theorem vanish (T : U →* U) (R : U →* H) (ann : ∀ u : U, u^q=1)
    (gen : orderOf (b:ZMod q)=q-1) (hi : i<q-1) (pos : 0 < i) {u : U}
    (eig : T u ^ (b^i) = u) (fixed : R (T u)=R u) : R u = 1 := by
  have tors : R u ^ q=1 := by rw [←map_pow,ann,map_one]
  have e : R u ^ (b^i) = R u ^ 1 := by rw [pow_one,←fixed,←map_pow,eig,fixed]
  apply separate tors e
  intro h
  have h' : (b:ZMod q)^i=1 := by simpa using h
  have dv := orderOf_dvd_of_pow_eq_one h'
  rw [gen] at dv
  exact hi.not_ge (Nat.le_of_dvd pos dv)

#print axioms distinct
#print axioms eigen
#print axioms loc_div
#print axioms vanish

end
end Proofs.Beal.VariableOrbitRankWeight
