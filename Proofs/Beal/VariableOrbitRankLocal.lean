module

public import Proofs.Beal.VariableOrbitRankQuotient
public import Proofs.Beal.VariableSplitLambdaPower
import Mathlib.Tactic

/-! # Prime powers and rotation differences on the local quotient

The factorization of the prime through q−1 differences gives one
inclusion of images. For the reverse inclusion, reduce the cyclotomic
polynomial modulo q, then evaluate the integral cofactor on the group.
This also transfers injectivity without finiteness assumptions.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankLocal
noncomputable section
open Finset Polynomial VariableSplitThirdChain VariableOrbitRankQuotient
set_option maxHeartbeats 850000

variable (q : ℕ) [hq : Fact q.Prime]

private theorem factor :
    ∃ H : ℤ[X], (1-X)^(q-1) = (-1)^(q-1) * cyclotomic q ℤ + H * (q:ℤ[X]) := by
  have cycl : cyclotomic q (ZMod q) = (X-1)^(q-1) := by
    have nz : (X-1 : (ZMod q)[X]) ≠ 0 := by simpa only [C_1] using X_sub_C_ne_zero (1:ZMod q)
    apply mul_right_cancel₀ nz
    rw [cyclotomic_prime_mul_X_sub_one,←pow_succ,Nat.sub_add_cancel hq.out.one_le,
      sub_pow_char,one_pow]
  let P : ℤ[X] := (1-X)^(q-1) - (-1)^(q-1) * cyclotomic q ℤ
  have red : P.map (Int.castRingHom (ZMod q)) = 0 := by
    simp only [P,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_one,
      Polynomial.map_neg,Polynomial.map_mul,Polynomial.map_X,map_cyclotomic,cycl]
    rw [←mul_pow,neg_one_mul,neg_sub,sub_self]
  have dv : C (q:ℤ) ∣ P := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := congrArg (fun f : (ZMod q)[X] => f.coeff j) red
    simpa only [coeff_map,coeff_zero,Int.coe_castRingHom] using h
  obtain ⟨H,hH⟩ := dv
  refine ⟨H,?_⟩
  rw [map_natCast] at hH
  rw [mul_comm H]
  exact sub_eq_iff_eq_add'.mp hH

theorem additive {A : Type*} [AddCommGroup A] (r : AddMonoid.End A)
    (norm : ∀ x, ∑ i ∈ range q, r^[i] x = 0) :
    ∃ f : A →+ A, ∀ x, (fun y => y-r y)^[q-1] x = f (q • x) := by
  obtain ⟨H,hH⟩ := factor q
  have e := congrArg (aeval r) hH
  rw [map_pow,map_sub,map_one,aeval_X,map_add,map_mul,
    VariableSplitLambdaPower.norm_zero r norm,mul_zero,zero_add,map_mul,map_natCast] at e
  exact ⟨aeval r H,fun x => congrArg (fun f : AddMonoid.End A => f x) e⟩

variable {J H : Type*} [CommGroup J] [CommGroup H]
    (ρ : J →* J) (norm : ∀ x, ∏ i ∈ range q, ρ^[i] x = 1)
include norm

theorem factorization : ∃ f : J →* J, ∀ x, (D ρ)^[q-1] x = f (x^q) := by
  have ha (x : Additive J) : ∑ i ∈ range q, ρ.toAdditive^[i] x = 0 := by
    have e := congrArg Additive.ofMul (norm x.toMul)
    rw [ofMul_prod] at e
    exact e
  obtain ⟨f,hf⟩ := additive q ρ.toAdditive ha
  exact ⟨f.toMultiplicative,fun x => congrArg Additive.toMul (hf (Additive.ofMul x))⟩

theorem power (inj : Function.Injective (D ρ)) :
    Function.Injective (fun x : J => x^q) := by
  obtain ⟨f,e⟩ := factorization q ρ norm
  intro x y h
  apply inj.iterate (q-1)
  rw [e,e]
  exact congrArg f h

theorem image (x : J) : (∃ y, x=y^q) ↔ ∃ y, (D ρ)^[q-1] y=x := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨b,e⟩ := VariableSplitLambdaPower.difference ρ norm 1 y
    rw [mul_one,pow_one q] at e
    exact ⟨_,e⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨f,e⟩ := factorization q ρ norm
    exact ⟨f y,by rw [e,map_pow]⟩

theorem quotient {T : J} (fix : ρ T=T) (χ : J →* H)
    (inv : ∀ x, χ (ρ x) = χ x) (gen : ∀ x, ρ x=x → ∃ n : ℤ, x=T^n)
    (tors : T^q=1) (nz : χ T≠1) : Function.Injective (fun x : ModOut T => x^q) :=
  power q (rotate ρ fix) (orbit ρ fix norm) (injective ρ fix χ inv gen tors nz)

theorem quotient_image {T : J} (fix : ρ T=T) (x : ModOut T) :
    (∃ y, x=y^q) ↔ ∃ y, (D (rotate ρ fix))^[q-1] y=x :=
  image q (rotate ρ fix) (orbit ρ fix norm) x

#print axioms additive
#print axioms factorization
#print axioms power
#print axioms image
#print axioms quotient
#print axioms quotient_image

end
end Proofs.Beal.VariableOrbitRankLocal
