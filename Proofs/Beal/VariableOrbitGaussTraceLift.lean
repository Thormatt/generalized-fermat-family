module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # The inverse power residue character over a finite field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussTraceLift

noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p : ℕ} [hp : Fact p.Prime]
    {R : Type*} [CommRing R] {z : R} {M : Type*} [Field M] {w : M}

/-- Equal powers of the chosen residue root lift to equal powers of z. -/
theorem agrees (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w p)
    {a b : ℕ} (e : w^a=w^b) : z^a=z^b := by
  rw [pow_eq_pow_mod a hw.pow_eq_one,pow_eq_pow_mod b hw.pow_eq_one] at e
  rw [pow_eq_pow_mod a hz.pow_eq_one,pow_eq_pow_mod b hz.pow_eq_one,
    hw.pow_inj (Nat.mod_lt a hp.out.pos) (Nat.mod_lt b hp.out.pos) e]

variable [Finite M]

theorem witness (dv : p ∣ Nat.card M-1) :
    ∃ x : Mˣ, (x:M)^((Nat.card M-1)/p)≠1 := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Mˣ)
  rw [Nat.card_units] at hx
  refine ⟨x,fun e => ?_⟩
  have h := orderOf_dvd_of_pow_eq_one (show x^((Nat.card M-1)/p)=1 from Units.ext (by
    rw [Units.val_pow_eq_pow_val,Units.val_one,e]))
  rw [hx] at h
  have n : 0<Nat.card M-1 := by rw [←Nat.card_units]; exact Nat.card_pos
  exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd n dv) hp.out.pos)
    (Nat.div_lt_self n hp.out.one_lt) h

/-- Choose exponents modulo p using the residue root w. The resulting lift
is a homomorphism even when the selected integer exponents are not additive. -/
theorem lift (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w p)
    (dv : p ∣ Nat.card M-1) :
    ∃ c : Mˣ →* Rˣ, c≠1 ∧ ∀ x : Mˣ, ∃ n : ℕ,
      (c x:R)=z^n ∧ w^n * (x:M)^((Nat.card M-1)/p)=1 := by
  let d := (Nat.card M-1)/p
  have dval : d*p=Nat.card M-1 := Nat.div_mul_cancel dv
  have roots (x : Mˣ) : (((x:M)^d)⁻¹)^p=1 := by
    let _ := Fintype.ofFinite M
    rw [inv_pow,←pow_mul,dval,Nat.card_eq_fintype_card,
      FiniteField.pow_card_sub_one_eq_one _ x.ne_zero,inv_one]
  choose n bound spec using fun x => hw.eq_pow_of_pow_eq_one (roots x)
  let Z := (hz.isUnit hp.out.ne_zero).unit
  have vz : (Z:R)=z := rfl
  let c : Mˣ →* Rˣ :=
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
  have eq (x : Mˣ) : (c x:R)=z^(n x) := by
    change (↑(Z^(n x)):R)=_
    rw [Units.val_pow_eq_pow_val,vz]
  have eval (x : Mˣ) : w^n x * (x:M)^d=1 := by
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
end Proofs.Beal.VariableOrbitGaussTraceLift
