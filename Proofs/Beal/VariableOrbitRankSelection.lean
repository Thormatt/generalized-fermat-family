module

public import Proofs.Beal.VariableOrbitRankDetect
public import Proofs.Beal.VariableOrbitRankArtinLine
public import Proofs.Beal.VariableOrbitProjectZero
public import Proofs.Beal.VariableOrbitArtinAction
public import Proofs.Beal.VariableOrbitRayOneCross
import Mathlib.Tactic

/-! # Simultaneous Artin characters of virtual locally killed classes

Choose a character for each class in any prescribed set. Taking quotients
of two representatives preserves both arithmetic hypotheses. Thus the
choices are injective, even if the set lacks the identity. The same
choices respect every specified eigensymmetry of each radical.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankSelection
noncomputable section
open NumberField IsDedekindDomain VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableExclusion (powerClass)
open VariableClassAction (action)
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitWittInclude (ext)
open VariableOrbitProjectZero (Virtual)
open VariableOrbitRankMultiplier (Pairs multiplier)
open VariableOrbitRankDetect (Line)
open VariableOrbitArtinDetect (Detect)
open VariableOrbitRayReciprocity (Principal)
open scoped IsMulCommutative
set_option maxHeartbeats 3500000
set_option maxRecDepth 8500

section General
variable {q : ℕ} [Fact q.Prime] {E : Type} [Field E] [NumberField E]

/-- The exponent on the character is the exponent on roots of unity
divided by the exponent on the radical, computed modulo q. -/
def Weight (ξ : E) (c : PowerClasses q E) (χ : ClassGroup (𝓞 E) →* rootsOfUnity q E) : Prop :=
  ∀ (σ : E ≃+* E) (k s m : ℕ), σ ξ=ξ^s → powerMap q σ.toRingHom c=c^k →
    k*m ≡ s [MOD q] → ∀ C, χ (action E σ C) = χ C ^ m

theorem character [IsTotallyComplex E] (recip : Principal) (detect : Detect)
    {ξ : E} (hz : IsPrimitiveRoot ξ q) {x : Eˣ}
    (line : powerClass q x ≠ 1 → Line q x) :
    ∃ χ, Pairs q x χ ∧ Weight ξ (powerClass q x) χ ∧ (χ=1 ↔ powerClass q x=1) := by
  by_cases live : powerClass q x=1
  · exact ⟨1,VariableOrbitRankMultiplier.trivial hz live,
      fun _ _ _ _ _ _ _ _ => by simp,iff_of_true rfl live⟩
  obtain ⟨L,fl,nl,al,fd,ab,sp,τ,_,nt,ur⟩ := line live
  obtain ⟨χ,⟨C,nc⟩,ev⟩ := VariableOrbitArtinClass.character recip detect ur nt
  let e := multiplier hz live L
  refine ⟨e.toMonoidHom.comp χ,VariableOrbitRankMultiplier.pairs hz live χ ur ev,?_,?_⟩
  · intro σ k s m moved eig eq D
    obtain ⟨ρ,compat,cross⟩ := VariableOrbitRayOneCross.all L hz live σ moved eig
    have step (t : Gal(L/E)) (z : L) : ρ (t z)=(t^m) (ρ z) := by
      simpa only [pow_one] using cross 1 m (by rwa [mul_one]) t z
    have act := VariableOrbitArtinAction.equivariant σ ρ compat χ ur ev (powMonoidHom m) step D
    change e (χ (action E σ D)) = e (χ D) ^ m
    rw [act,←map_pow]
    rfl
  · refine iff_of_false (fun h => nc (e.injective ?_)) live
    rw [map_one]
    exact DFunLike.congr_fun h C

end General

variable {p q : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q]
    (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (i : K →+* M) (recip : Principal) (detect : Detect)
    (S : Set (PowerClasses q E)) (virt : ∀ c ∈ S, Virtual q c)
    (locs : ∀ c ∈ S, ∀ d, powerMap q ((ext q i).comp (small E h hw d)) c = 1)

include ord recip detect virt locs

theorem marked :
    ∃ f : S ↪ (ClassGroup (𝓞 E) →* rootsOfUnity q E), ∀ c : S,
      Weight (xi E h) c.val (f c) ∧ (f c=1 ↔ c.val=1) := by
  let _ := IsCyclotomicExtension.Rat.isTotallyComplex E
    (h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos))
  let R (x : Eˣ) :=
    (∀ P : HeightOneSpectrum (𝓞 E), (q:ℤ) ∣ WithZero.log (P.valuation E (x:E))) ∧
    ∀ d, powerMap q ((ext q i).comp (small E h hw d)) (powerClass q x) = 1
  have line (x : Eˣ) (hx : R x) (live : powerClass q x ≠ 1) : Line q x :=
    VariableOrbitRankArtinLine.extension E h hw ord i live hx.2 hx.1
  refine VariableOrbitRankDetect.selection detect (xi_primitive E h) S R
    (fun c χ => Weight (xi E h) c χ ∧ (χ=1 ↔ c=1)) ?_ ?_
    (fun x hx => character recip detect (xi_primitive E h) (line x hx))
  · intro c hc
    obtain ⟨x,e,dv⟩ := virt c hc
    exact ⟨x,e,dv,by rw [e]; exact locs c hc⟩
  · intro x y hx hy
    apply line
    constructor
    · intro P
      rw [Units.val_div_eq_div_val,map_div₀,WithZero.log_div
        ((P.valuation E).ne_zero_iff.mpr x.ne_zero) ((P.valuation E).ne_zero_iff.mpr y.ne_zero)]
      exact dvd_sub (hx.1 P) (hy.1 P)
    · intro d
      rw [map_div,map_div,hx.2 d,hy.2 d,div_one]

theorem selection :
    ∃ f : S ↪ (ClassGroup (𝓞 E) →* rootsOfUnity q E), ∀ c : S, Weight (xi E h) c.val (f c) := by
  obtain ⟨f,hf⟩ := marked E h hw ord i recip detect S virt locs
  exact ⟨f,fun c => (hf c).1⟩

#print axioms character
#print axioms marked
#print axioms selection

end
end Proofs.Beal.VariableOrbitRankSelection
