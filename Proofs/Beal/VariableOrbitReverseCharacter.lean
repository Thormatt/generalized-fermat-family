module

public import Proofs.Beal.VariableOrbitBernoulliOdd
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic

/-! # Odd roots of the rational conductor polynomial give primitive Dirichlet characters -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseCharacter
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitGroupPolynomial (powers)
open VariableOrbitBernoulliOdd (half)
variable {p : ℕ} [hp : Fact p.Prime] {g : (ZMod p)ˣ} {z : ℂ}
local notation "U" => (ZMod p)ˣ

theorem full (gen : orderOf g=p-1) : (range (p-1)).image (fun i => g^i) = univ := by
  apply eq_univ_of_card
  rw [card_image_of_injOn (powers gen),card_range,ZMod.card_units p]

theorem character (gen : orderOf g=p-1) (per : z^(p-1)=1) :
    ∃ χ : DirichletCharacter ℂ p, ∀ i : ℕ, χ ((g^i:U):ZMod p)=z^i := by
  have all (u : U) : ∃ i : ℕ, g^i=u := by
    obtain ⟨i,_,eq⟩ := mem_image.mp ((full gen).symm ▸ mem_univ u :
      u ∈ (range (p-1)).image (fun i => g^i))
    exact ⟨i,eq⟩
  choose idx hidx using all
  let f (u : U) := z^(idx u)
  have val (i : ℕ) : f (g^i) = z^i := by
    have e := pow_eq_pow_iff_modEq.mp (hidx (g^i))
    rw [gen] at e
    have m := e.of_dvd (orderOf_dvd_of_pow_eq_one per)
    exact (pow_mod_orderOf z _).symm.trans ((congrArg (z^·) m).trans (pow_mod_orderOf z i))
  let φ : U →* ℂ := {
    toFun := f
    map_one' := by simpa using val 0
    map_mul' := by
      intro u v
      rw [←hidx u,←hidx v,←pow_add,val,val,val,pow_add] }
  exact ⟨MulChar.ofUnitHom (MonoidHom.toHomUnits φ),fun i =>
    (MulChar.ofUnitHom_coe _ _).trans (val i)⟩

theorem odd (large : 2<p) (gen : orderOf g=p-1) (root : z^((p-1)/2)= -1) :
    ∃ χ : DirichletCharacter ℂ p, χ.IsPrimitive ∧ χ.Odd ∧
      ∀ i : ℕ, χ ((g^i:U):ZMod p)=z^i := by
  have per : z^(p-1)=1 := by rw [half large,pow_mul,root];norm_num
  obtain ⟨χ,values⟩ := character gen per
  have h : IsPrimitiveRoot (g:ZMod p) (p-1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr gen)
  have sign := (IsPrimitiveRoot.pow (Nat.sub_pos_of_lt hp.out.one_lt) h
    (half large)).eq_neg_one_of_two_right
  have parity := (values ((p-1)/2)).trans root
  rw [Units.val_pow_eq_pow_val,sign] at parity
  refine ⟨χ,?_,parity,values⟩
  rcases (Nat.dvd_prime hp.out).mp χ.conductor_dvd_level with one|top
  · have e := χ.eq_one_iff_conductor_eq_one.mpr one
    rw [e,DirichletCharacter.even_one] at parity
    norm_num at parity
  exact top

#print axioms character
#print axioms odd

end
end Proofs.Beal.VariableOrbitReverseCharacter
