module

public import Proofs.Beal.VariableOrbitCompositePlace
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # Lifting the full-order power character at any split prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeCharacter
open NumberField
noncomputable section
set_option maxHeartbeats 750000

variable {N ℓ : ℕ} [NeZero N] [hl : Fact ℓ.Prime]
    {K : Type*} [Field K] {z : K}

theorem divides {w : ZMod ℓ} (hw : IsPrimitiveRoot w N) : N ∣ ℓ-1 :=
  hw.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one (hw.ne_zero (NeZero.ne N)))

def Fits (hz : IsPrimitiveRoot z N) (φ : 𝓞 K →+* ZMod ℓ)
    (χ : MulChar (ZMod ℓ) (𝓞 K)) : Prop :=
  ∀ x : (ZMod ℓ)ˣ, ∃ n : ℕ,
    χ x = hz.toInteger^n ∧ φ (χ x) = (x : ZMod ℓ)^((ℓ-1)/N)

theorem character (hz : IsPrimitiveRoot z N)
    (φ : 𝓞 K →+* ZMod ℓ) (hφ : IsPrimitiveRoot (φ hz.toInteger) N) :
    ∃ χ : MulChar (ZMod ℓ) (𝓞 K), Fits hz φ χ := by
  let d := (ℓ-1)/N
  have dval : d*N=ℓ-1 := Nat.div_mul_cancel (divides hφ)
  have roots (x : (ZMod ℓ)ˣ) : ((x:ZMod ℓ)^d)^N=1 := by
    rw [←pow_mul,dval,ZMod.pow_card_sub_one_eq_one x.ne_zero]
  choose n _ spec using fun x => hφ.eq_pow_of_pow_eq_one (roots x)
  have agree {a b : ℕ} (e : (φ hz.toInteger)^a=(φ hz.toInteger)^b) :
      hz.toInteger^a=hz.toInteger^b := by
    have f : (φ hz.toInteger)^(a%N)=(φ hz.toInteger)^(b%N) := by
      rw [←pow_eq_pow_mod _ hφ.pow_eq_one,←pow_eq_pow_mod _ hφ.pow_eq_one,e]
    rw [pow_eq_pow_mod a hz.toInteger_isPrimitiveRoot.pow_eq_one,
      pow_eq_pow_mod b hz.toInteger_isPrimitiveRoot.pow_eq_one,
      hφ.pow_inj (Nat.mod_lt a (NeZero.pos N)) (Nat.mod_lt b (NeZero.pos N)) f]
  let Z := (hz.toInteger_isPrimitiveRoot.isUnit (NeZero.ne N)).unit
  have vz : (Z:𝓞 K)=hz.toInteger := rfl
  let c : (ZMod ℓ)ˣ →* (𝓞 K)ˣ :=
    { toFun := fun x => Z^(n x)
      map_one' := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val,vz,Units.val_one]
        exact (agree (a:=n 1) (b:=0) (by rw [spec];simp)).trans (pow_zero _)
      map_mul' := by
        intro x y
        apply Units.ext
        rw [←pow_add,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,vz]
        apply agree
        rw [pow_add,spec,spec,spec,Units.val_mul,mul_pow] }
  refine ⟨MulChar.ofUnitHom c,?_⟩
  intro x
  have eq : MulChar.ofUnitHom c x=hz.toInteger^(n x) := by
    rw [MulChar.ofUnitHom_coe]
    change (↑(Z^(n x)):𝓞 K)=_
    rw [Units.val_pow_eq_pow_val,vz]
  exact ⟨n x,eq,by rw [eq,map_pow,spec]⟩

theorem primitive {hz : IsPrimitiveRoot z N} {φ : 𝓞 K →+* ZMod ℓ}
    {χ : MulChar (ZMod ℓ) (𝓞 K)} (hφ : IsPrimitiveRoot (φ hz.toInteger) N)
    (fit : Fits hz φ χ) : IsPrimitiveRoot χ N := by
  constructor
  · apply MulChar.ext
    intro x
    obtain ⟨n,en,_⟩ := fit x
    rw [MulChar.pow_apply_coe,en,pow_right_comm,hz.toInteger_isPrimitiveRoot.pow_eq_one,
      one_pow,MulChar.one_apply_coe]
  intro a eq
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod ℓ)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hx
  obtain ⟨_,_,ev⟩ := fit x
  have pow : x^(((ℓ-1)/N)*a)=1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one,pow_mul,←ev,←map_pow,
      ←MulChar.pow_apply_coe,eq,MulChar.one_apply_coe,map_one]
  have dv := orderOf_dvd_of_pow_eq_one pow
  rw [hx] at dv
  have pos := Nat.sub_pos_of_lt hl.out.one_lt
  have d := divides hφ
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.div_pos (Nat.le_of_dvd pos d) (NeZero.pos N))
  rw [Nat.div_mul_cancel d]
  exact dv

#print axioms character
#print axioms primitive
end
end Proofs.Beal.VariableOrbitCompositeCharacter
