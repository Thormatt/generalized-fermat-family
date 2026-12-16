module

public import Proofs.Beal.VariableOrbitRayResidue
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic

/-! # Residue compatibility and the norm at a split prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayCard
open NumberField IsDedekindDomain VariableAmbient VariableWitt VariableIntegral
open VariableOrbitRayResidue
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [hq : Fact q.Prime]
    {M : Type*} [Field M] [Finite M] [CharP M q]
    {N : Type*} [Field N] [Finite N] [CharP N q]
    {E L : Type*} [Field E] [Field L]
set_option synthInstance.maxHeartbeats 150000

theorem natural (i : M →+* N) {a : order q M} {b : order q N}
    (h : (b:T q N) = VariableOrbitWittInclude.ext q i (a:T q M)) :
    residue q N b = i (residue q M a) := by
  obtain ⟨c,d,rfl⟩ := constant_term a
  have hd := IsIntegral.of_mem_of_fg (order q M) (xi_sub_integral q M).fg_adjoin_singleton
    (d:T q M) d.property
  have he := IsIntegral.map_of_comp_eq (WittVector.map (p:=q) i)
    (VariableOrbitWittInclude.ext q i) (RingHom.ext fun x =>
      (VariableOrbitWittInclude.integer q i x).symm) hd
  let e : order q N := ⟨_,integral_in_order q N he⟩
  have eq : b = algebraMap (W q N) (order q N) (WittVector.map i c) +
      uniformizer q N * e := by
    apply Subtype.ext
    change (b:T q N) = incl q N (WittVector.map i c) +
      (ξ q N - 1) * VariableOrbitWittInclude.ext q i (d:T q M)
    change (b:T q N) = VariableOrbitWittInclude.ext q i
      (incl q M c + (ξ q M - 1) * (d:T q M)) at h
    rw [h,map_add,map_mul,map_sub,map_one,VariableOrbitWittInclude.root,
      VariableOrbitWittInclude.integer]
  rw [eq,(residue q N).map_add,(residue q N).map_mul,residue_pi,zero_mul,add_zero,residue_base,
    (residue q M).map_add,(residue q M).map_mul,residue_pi,zero_mul,add_zero,residue_base]
  rfl

variable [NumberField E] [NumberField L] [Algebra E L]
    (g : E →+* T q (ZMod q)) (f : L →+* T q M) (i : ZMod q →+* M)
    (sq : ∀ y, f (algebraMap E L y) = VariableOrbitWittInclude.ext q i (g y))

theorem card : Nat.card (𝓞 E ⧸ (prime g).asIdeal) = q := by
  have onto : Function.Surjective (red g) := by
    intro a
    exact ⟨(a.val:𝓞 E),(map_natCast (red g) a.val).trans (ZMod.natCast_zmod_val a)⟩
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective onto).toEquiv).trans
    ((Nat.card_eq_fintype_card).trans (ZMod.card _))

theorem norm : Ideal.absNorm (prime g).asIdeal = q := by
  rw [Ideal.absNorm_apply]
  exact card g

include sq in
theorem over_prime : (prime f).asIdeal.LiesOver (prime g).asIdeal := by
  constructor
  apply Ideal.ext
  intro x
  change red g x = 0 ↔ red f (algebraMap (𝓞 E) (𝓞 L) x) = 0
  have eq : red f (algebraMap (𝓞 E) (𝓞 L) x) = i (red g x) :=
    natural i (a:=integer g x) (b:=integer f (algebraMap (𝓞 E) (𝓞 L) x)) (sq (x:E))
  rw [eq,map_eq_zero_iff _ i.injective]

#print axioms natural
#print axioms card
#print axioms norm
#print axioms over_prime

end
end Proofs.Beal.VariableOrbitRayCard
