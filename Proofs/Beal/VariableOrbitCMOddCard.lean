module

public import Proofs.Beal.VariableOrbitCMOddConductor
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-! # Counting odd characters trivial on the tame involution -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMOddCard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open NumberField
open Finset DirichletCharacter
open VariableAwayFields (Range residue residue_spec residue_square)
open VariableOrbitZeta (Character primitiveL)
open VariableOrbitCMSelection (selected)
open VariableOrbitParity (primitiveBernoulli oddChars)
open scoped Classical

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)

theorem prime : ((selected h).filter (fun χ => χ.conductor=p)).card = (p-1)/2 := by
  rw [VariableOrbitCMOddConductor.lifted,
    card_image_of_injective _ (changeLevel_injective (dvd_mul_right p q)),
    VariableOrbitParity.odd_count h.odd,Nat.totient_prime hp.out]

private theorem weight (χ : Character (p*q)) :
    (if χ ∈ selected h then (4:ℂ) else 0) =
      1 - χ (-1) - χ (residue h) + χ (-residue h) := by
  have a : χ (-1)^2=1 := by rw [←map_pow,neg_sq,one_pow,map_one]
  have b : χ (residue h)^2=1 := by rw [←map_pow,sq,residue_square,map_one]
  have mul : χ (-residue h) = χ (-1) * χ (residue h) := by rw [← map_mul,neg_one_mul]
  simp only [VariableOrbitCMOddConductor.signs,mul]
  rcases sq_eq_one_iff.mp a with x|x <;> rcases sq_eq_one_iff.mp b with y|y <;>
    norm_num [x,y]

variable [ho : Fact (Odd q)]
include ho

theorem card : (selected h).card = (p-1)*(q-1)/4 := by
  let _ : Fact (2<p) := ⟨h.odd⟩
  let _ : Fact (2<q) := ⟨by have := hq.out.two_le; obtain ⟨a,ha⟩ := ho.out; omega⟩
  let _ : Fact (2<p*q) := ⟨h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  have nr : residue h ≠ 1 := by
    intro e
    apply ZMod.neg_one_ne_one (n:=p)
    have eq := congrArg (ZMod.castHom (dvd_mul_right p q) (ZMod p)) e
    rwa [map_one,ZMod.castHom_apply,ZMod.cast_eq_val,(residue_spec h).1] at eq
  have nn : -residue h ≠ 1 := by
    intro e
    apply ZMod.neg_one_ne_one (n:=q)
    have eq := congrArg (ZMod.castHom (dvd_mul_left q p) (ZMod q)) e
    rwa [map_one,map_neg,ZMod.castHom_apply,ZMod.cast_eq_val,(residue_spec h).2] at eq
  have eq := sum_congr (s₁:=univ) rfl (fun χ _ => weight h χ)
  rw [←sum_filter,show univ.filter (fun χ => χ ∈ selected h) = selected h by ext; simp,
    sum_const,nsmul_eq_mul,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    sum_characters_eq_zero ℂ nn,sum_characters_eq_zero ℂ nr,
    sum_characters_eq_zero ℂ ZMod.neg_one_ne_one,sub_zero,sub_zero,add_zero,
    sum_const,nsmul_eq_mul,mul_one,card_univ,←Nat.card_eq_fintype_card,
    card_eq_totient_of_hasEnoughRootsOfUnity,
    Nat.totient_mul ((Nat.coprime_primes hp.out hq.out).mpr h.ne.symm),
    Nat.totient_prime hp.out,Nat.totient_prime hq.out] at eq
  have e : (selected h).card * 4 = (p-1)*(q-1) := by exact_mod_cast eq
  rw [←e,Nat.mul_div_cancel _ (by decide : 0<4)]

#print axioms prime
#print axioms card

end
end Proofs.Beal.VariableOrbitCMOddCard
