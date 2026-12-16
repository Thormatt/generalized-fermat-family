module

public import Proofs.Beal.VariableOrbitRayExtensionCard
public import Proofs.Beal.VariableOrbitRayExtensionIndex
public import Mathlib.RingTheory.Frobenius
import Mathlib.Tactic

/-! # Arithmetic Frobenius over a finite residue extension -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayExtensionFrob
open NumberField IsDedekindDomain VariableAmbient VariableWitt VariableIntegral
open VariableOrbitRayResidue
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [CharP K q]
    {M : Type*} [Field M] [Finite M] [CharP M q]
    {E L : Type*} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
    (g : E →+* T q K) (f : L →+* T q M) (i : K →+* M)
    (sq : ∀ y, f (algebraMap E L y) = VariableOrbitWittInclude.ext q i (g y))
    {x : 𝓞 E} (hx : g (x:E) = ξ q K)
    {p n : ℕ} [Fact p.Prime]
    (size : Nat.card K = q^n) (ord : orderOf (q:ZMod p) = n)
    {z : 𝓞 E} (hz : IsPrimitiveRoot (red g z) p)

section Motion
variable [IsGalois E L] (τ : Gal(L/E)) (h : ℕ)
    (move : ∀ y, VariableOrbitWittInclude.ext q (iterateFrobenius M q n) (f y) = f ((τ^h) y))

include sq size ord hz move in
theorem arithmetic : IsArithFrobAt (𝓞 E) (τ^h) (prime f).asIdeal := by
  let _ := VariableOrbitRayExtensionIndex.over_prime g f i sq
  have c : Nat.card (𝓞 E ⧸ (prime f).asIdeal.under (𝓞 E)) = q^n := by
    rw [← Ideal.over_def (prime f).asIdeal (prime g).asIdeal]
    exact VariableOrbitRayExtensionCard.card g size ord hz
  intro y
  rw [c,mem,map_sub,map_pow,sub_eq_zero]
  exact VariableOrbitRayCard.natural (iterateFrobenius M q n)
    (a:=integer f y) (b:=integer f ((τ^h) • y)) (move (y:L)).symm

include sq hx size ord hz move in
theorem eq :
    arithFrobAt (S:=𝓞 L) (𝓞 E) Gal(L/E) (prime f).asIdeal = τ^h := by
  have act := arithmetic g f i sq size ord hz τ h move
  have hm := (IsArithFrobAt.arithFrobAt (𝓞 E) Gal(L/E)
    (prime f).asIdeal).mul_inv_mem_inertia act
  rw [VariableOrbitRayExtensionIndex.inertia g f i sq hx,Subgroup.mem_bot,mul_inv_eq_one] at hm
  exact hm
end Motion

include size ord hz in
/-- Two maps reducing at the same prime differ on every residue by
the same power of coefficient Frobenius. -/
theorem conjugate (g' : E →+* T q K) (same : prime g = prime g') :
    ∃ k : ℕ, k < n ∧ ∀ y : 𝓞 E, red g' y = red g y ^ (q^k) := by
  let A := 𝓞 E ⧸ RingHom.ker (red g)
  let e : A ≃+* K :=
    RingHom.quotientKerEquivOfSurjective (VariableOrbitRayExtensionCard.onto g size ord hz)
  let b : A →+* K := Ideal.Quotient.lift _ (red g') (by
    intro y hy
    change y ∈ (prime g).asIdeal at hy
    rw [same,mem] at hy
    exact hy)
  let u := b.comp e.symm.toRingHom
  let _ := ZMod.algebra K q
  let σ : K →ₐ[ZMod q] K := { u with
    commutes' := fun r => DFunLike.congr_fun
      (RingHom.ext_zmod (u.comp (algebraMap (ZMod q) K)) (algebraMap (ZMod q) K)) r }
  obtain ⟨k,hk⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod q) K).surjective σ
  have deg : Module.finrank (ZMod q) K = n := by
    rw [Module.natCard_eq_pow_finrank (K:=ZMod q),Nat.card_zmod] at size
    exact (Nat.pow_right_injective hq.out.one_lt) size
  refine ⟨k.val,k.isLt.trans_eq deg,fun y => ?_⟩
  let t : A := Ideal.Quotient.mk _ y
  have f : σ (e t) = b t := by
    change b (e.symm (e t)) = _
    rw [e.symm_apply_apply]
  rw [← hk,AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,ZMod.card] at f
  exact f.symm

#print axioms arithmetic
#print axioms eq
#print axioms conjugate

end
end Proofs.Beal.VariableOrbitRayExtensionFrob
