module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # Lifting the inverse power residue character

Choose discrete logarithms of the inverse values in a specified residue
basis. Congruence modulo p makes the lift multiplicative.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussCharacter
noncomputable section
set_option maxHeartbeats 700000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {R : Type*} [CommRing R] {z : R} {w : ZMod q}

theorem agrees (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w p)
    {a b : ℕ} (e : w^a=w^b) : z^a=z^b := by
  have f : w^(a%p)=w^(b%p) := by
    rw [←pow_eq_pow_mod _ hw.pow_eq_one,←pow_eq_pow_mod _ hw.pow_eq_one,e]
  rw [pow_eq_pow_mod a hz.pow_eq_one,pow_eq_pow_mod b hz.pow_eq_one,
    hw.pow_inj (Nat.mod_lt a hp.out.pos) (Nat.mod_lt b hp.out.pos) f]

theorem witness (dv : p ∣ q-1) : ∃ x : (ZMod q)ˣ, (x:ZMod q)^((q-1)/p)≠1 := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod q)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hx
  refine ⟨x,fun e => ?_⟩
  have h := orderOf_dvd_of_pow_eq_one (show x^((q-1)/p)=1 from Units.ext (by
    rw [Units.val_pow_eq_pow_val,Units.val_one,e]))
  rw [hx] at h
  have n : 0<q-1 := Nat.sub_pos_of_lt hq.out.one_lt
  exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd n dv) hp.out.pos)
    (Nat.div_lt_self n hp.out.one_lt) h

theorem lift (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w p)
    (dv : p ∣ q-1) :
    ∃ c : (ZMod q)ˣ →* Rˣ, c≠1 ∧ ∀ x : (ZMod q)ˣ, ∃ n : ℕ,
      (c x:R)=z^n ∧ w^n * (x:ZMod q)^((q-1)/p)=1 := by
  let d := (q-1)/p
  have dval : d*p=q-1 := Nat.div_mul_cancel dv
  have roots (x : (ZMod q)ˣ) : (((x:ZMod q)^d)⁻¹)^p=1 := by
    rw [inv_pow,←pow_mul,dval,ZMod.pow_card_sub_one_eq_one x.ne_zero,inv_one]
  choose n bound spec using fun x => hw.eq_pow_of_pow_eq_one (roots x)
  let Z := (hz.isUnit hp.out.ne_zero).unit
  have vz : (Z:R)=z := rfl
  let c : (ZMod q)ˣ →* Rˣ :=
    { toFun := fun x => Z^(n x)
      map_one' := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val,vz,Units.val_one]
        exact (agrees hz hw (b:=0) (by rw [spec];simp)).trans (pow_zero _)
      map_mul' := by
        intro x y
        apply Units.ext
        rw [←pow_add,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,vz]
        apply agrees hz hw
        rw [pow_add,spec,spec,spec,Units.val_mul,mul_pow,mul_inv] }
  have eq (x : (ZMod q)ˣ) : (c x:R)=z^(n x) := by
    change (↑(Z^(n x)):R)=_
    rw [Units.val_pow_eq_pow_val,vz]
  have eval (x : (ZMod q)ˣ) : w^n x * (x:ZMod q)^d=1 := by
    rw [spec,inv_mul_cancel₀ (pow_ne_zero _ x.ne_zero)]
  refine ⟨c,?_,fun x => ⟨n x,eq x,eval x⟩⟩
  intro e
  obtain ⟨x,hx⟩ := witness dv
  have f := eq x
  rw [e,MonoidHom.one_apply,Units.val_one] at f
  have n0 := hz.pow_inj (bound x) hp.out.pos (f.symm.trans (pow_zero z).symm)
  have g := eval x
  rw [n0,pow_zero,one_mul] at g
  exact hx g

#print axioms witness
#print axioms lift
end
end Proofs.Beal.VariableOrbitGaussCharacter
