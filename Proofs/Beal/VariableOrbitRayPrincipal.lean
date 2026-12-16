module

public import Proofs.Beal.VariableOrbitRayBlock
public import Proofs.Beal.VariableOrbitRayCyclic
public import Proofs.Beal.VariableOrbitRayFrobenius
import Mathlib.Tactic

/-! # From arithmetic Frobenius products to all weighted relations -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayPrincipal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain
open scoped IsMulCommutative
open VariableOrbitRayFourier (residue)
open VariableOrbitRayBlock (extend)
open VariableOrbitRayObstruction (Relations)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "I" => (ZMod p)ˣ

theorem row {G : Type*} [CommGroup G] (τ : G) (ord : orderOf τ=q) (dv : p ∣ q-1)
    (h : I → ℕ) (b : I) (principal :
      ∏ d : I, (τ ^ h (b*d)) ^ ((d:P).val*((q-1)/p)) = 1) :
    ∑ d : I, residue q (d:P)*(h (b*d):Q)=0 := by
  simp only [←pow_mul,Finset.prod_pow_eq_pow_sum,←Finset.sum_mul,
    ←mul_assoc] at principal
  have fac : (q-1)/p<q := lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt hq.out.pos one_pos)
  have pos : 0<(q-1)/p := Nat.div_pos (Nat.le_of_dvd
    (Nat.sub_pos_of_lt hq.out.one_lt) dv) hp.out.pos
  have hdiv := orderOf_dvd_of_pow_eq_one principal
  rw [ord] at hdiv
  have m := (hq.out.dvd_mul.mp hdiv).resolve_right (Nat.not_dvd_of_pos_of_lt pos fac)
  have z := (ZMod.natCast_eq_zero_iff _ q).mpr m
  simp only [Nat.cast_sum,Nat.cast_mul] at z
  simpa only [residue,mul_comm] using z

theorem relations {G : Type*} [CommGroup G] (τ : G) (ord : orderOf τ=q) (dv : p ∣ q-1)
    (h : I → ℕ) (principal : ∀ b : I,
      ∏ d : I, (τ ^ h (b*d)) ^ ((d:P).val*((q-1)/p)) = 1) :
    Relations (extend q h) := by
  intro a na
  let b : I := Units.mk0 a na
  rw [←row τ ord dv h b (principal b)]
  symm
  apply Fintype.sum_of_injective (fun d : I => (d:P)) Units.val_injective
  · intro d nd
    have dz : d=0 := by
      by_contra nz
      exact nd ⟨Units.mk0 d nz,rfl⟩
    simp [dz,residue]
  intro d
  change _ = residue q (d:P)*extend q h ((b*d:I):P)
  rw [extend,dite_eq_right (b*d).ne_zero]
  rw [show Units.mk0 ((b*d:I):P) (b*d).ne_zero=b*d from Units.ext rfl]

/-- The global class field theory input for lists of p−1 places.
Extra entries with multiplicity zero are allowed. -/
def Principal (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [NumberField E] : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [Algebra E L] [FiniteDimensional E L]
    [IsAbelianGalois E L] (v : (ZMod p)ˣ → HeightOneSpectrum (𝓞 E)) (w : (ZMod p)ˣ → HeightOneSpectrum (𝓞 L))
    (x : 𝓞 E), x ≠ 0 → (∀ P' : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 E) P'.asIdeal) →
    Function.Injective v → (∀ d, (w d).asIdeal.LiesOver (v d).asIdeal) →
    (∀ P' : HeightOneSpectrum (𝓞 E), x ∈ P'.asIdeal → P' ∈ Set.range v) →
    ∏ d, (arithFrobAt (S:=𝓞 L) (𝓞 E) Gal(L/E) (w d).asIdeal) ^
      multiplicity (v d).asIdeal (Ideal.span {x})=1

#print axioms relations
#print axioms Principal

end
end Proofs.Beal.VariableOrbitRayPrincipal
