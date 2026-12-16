module

public import Proofs.Beal.VariableOrbitShiftRational
public import Proofs.Beal.VariableOrbitShiftVirtual
public import Proofs.Beal.VariableOrbitShiftReflect
import Mathlib.Tactic

/-! # The absolute norm kills the common rational residue at every small place -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftNorm
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableAmbient VariableCover VariableLocalization
open VariableRealFactor (O)
open VariableOrbitShiftVirtual (image cl)
open VariableOrbitRayAuxDirect (Virtual)
open VariableOrbitRayTraceBranch (small)
open VariableExclusion (powerClass)
open Finset
set_option synthInstance.maxHeartbeats 180000
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {B : Type*} [Field B] [NumberField B]

omit hq in
theorem absolute (odd : Odd q) {u : O B} (hu : Virtual q u) :
    ∃ n : ℤ, Algebra.intNorm ℤ (𝓞 B) (algebraMap (O B) (𝓞 B) u) = n^q := by
  obtain ⟨I,hI⟩ := hu
  let j := algebraMap (O B) (𝓞 B)
  have e : (I.map j)^q=Ideal.span {j u} := by
    rw [←Ideal.map_pow,hI,Ideal.map_span,Set.image_singleton]
  have n := congrArg Ideal.absNorm e
  rw [map_pow,Ideal.absNorm_span_singleton] at n
  rw [Algebra.intNorm_eq_norm]
  have a : (Algebra.norm ℤ (j u)).natAbs=(((Ideal.absNorm (I.map j):ℤ)^q).natAbs) := by
    rw [Int.natAbs_pow,Int.natAbs_natCast,n]
  rcases Int.natAbs_eq_natAbs_iff.mp a with eq|eq
  · exact ⟨_,eq⟩
  · exact ⟨-(Ideal.absNorm (I.map j):ℤ),eq.trans (odd.neg_pow _).symm⟩

omit hq in
theorem product (p : ℕ) [IsCyclotomicExtension {p} ℚ B] (odd : Odd q) {u : O B} (hu : Virtual q u) :
    ∃ n : ℤ, ∏ τ : Gal(B/ℚ), τ (algebraMap (O B) B u)=(n:B)^q := by
  have : IsGalois ℚ B := IsCyclotomicExtension.isGalois {p} ℚ B
  obtain ⟨n,e⟩ := absolute odd hu
  have b := congrArg (algebraMap ℤ B) e
  rw [IsScalarTower.algebraMap_apply ℤ ℚ B (Algebra.intNorm _ _ _),
    Algebra.algebraMap_intNorm (L:=B),Algebra.norm_eq_prod_automorphisms,
    ←IsScalarTower.algebraMap_apply (O B) (𝓞 B) B,map_pow] at b
  exact ⟨n,b⟩

omit hq hp in
private theorem cancel {L : Type*} [Field L] (odd : Odd q) (cop : q.Coprime (p-1))
    (x : Lˣ) {v w : L} (eq : (x:L)^(p-1)*v^q=w^q) (nv : v≠0) :
    powerClass q x=1 := by
  have nz : w≠0 := by
    intro z
    rw [z,zero_pow odd.pos.ne'] at eq
    exact mul_ne_zero (pow_ne_zero _ x.ne_zero) (pow_ne_zero _ nv) eq
  let t : Lˣ := Units.mk0 (w/v) (div_ne_zero nz nv)
  have b : x^(p-1)=t^q := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,
      show (t:L)=w/v from rfl,div_pow,eq_div_iff (pow_ne_zero _ nv),eq]
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←cop]
  refine Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (VariableKernel.classes_exponent _))
    (orderOf_dvd_of_pow_eq_one ?_)
  rw [←map_pow,b,map_pow,VariableKernel.classes_exponent]

variable [IsCyclotomicExtension {p} ℚ B]
variable {K : Type*} [Field K] [Finite K] [CharP K q]

theorem at_place (odd : Odd q) (cop : q.Coprime (p-1)) (f : B →+* T q K)
    {u : O B} (nu : u≠0) (hu : Virtual q u) {r : ℤ} (nr : ¬(q:ℤ)∣r)
    (cong : (q:O B)^2 ∣ u-(r:O B)) : cl q f nu=1 := by
  obtain ⟨n,norm⟩ := product (p:=p) odd hu
  choose v hv using fun τ : Gal(B/ℚ) =>
    VariableOrbitShiftRational.representative (f.comp τ.toRingEquiv.toRingHom) odd nr cong
  have rep (τ : Gal(B/ℚ)) :
      f (τ (algebraMap (O B) B u))=(r:T q K)*(v τ)^q := hv τ
  let w := ∏ τ : Gal(B/ℚ), v τ
  have nw : w≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro τ _
    have n : f (τ (algebraMap (O B) B u))≠0 :=
      (map_ne_zero_iff f f.injective).mpr ((map_ne_zero_iff τ τ.injective).mpr
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (O B) B)).mpr nu))
    intro z
    exact n (by rw [rep,z,zero_pow odd.pos.ne',mul_zero])
  have e := congrArg f norm
  rw [map_prod,map_pow,map_intCast] at e
  simp only [rep,prod_mul_distrib,prod_const,card_univ,prod_pow] at e
  have card : Fintype.card Gal(B/ℚ)=p-1 := by
    rw [Fintype.card_congr (IsCyclotomicExtension.Rat.galEquivZMod p B).toEquiv,
      ZMod.card_units]
  rw [card] at e
  obtain ⟨v₀,v0⟩ := VariableOrbitShiftRational.representative f odd nr cong
  apply cancel odd cop (image f nu) (v:=w) (w:=(n:T q K)*v₀^(p-1)) _ nw
  change f (algebraMap (O B) B u)^(p-1) * w^q = _
  rw [v0,mul_pow,mul_pow,pow_right_comm v₀,←e]
  unfold w
  ring

variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {w : K}

theorem locs (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
    (odd : Odd q) (cop : q.Coprime (p-1)) (f : B →+* E)
    {u : O B} (nu : u≠0) (hu : Virtual q u) {r : ℤ} (nr : ¬(q:ℤ)∣r)
    (cong : (q:O B)^2 ∣ u-(r:O B)) :
    ∀ d, powerMap q (small E h hw d) (cl q f nu)=1 := by
  intro d
  have mv : Units.map (small E h hw d).toMonoidHom (image f nu) =
      image ((small E h hw d).comp f) nu := Units.ext rfl
  change powerClass q (Units.map (small E h hw d).toMonoidHom (image f nu))=1
  rw [mv]
  exact at_place odd cop ((small E h hw d).comp f) nu hu nr cong

#print axioms absolute
#print axioms product
#print axioms at_place
#print axioms locs

end
end Proofs.Beal.VariableOrbitShiftNorm
