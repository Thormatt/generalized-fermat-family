module

public import Proofs.Beal.VariableOrbitUnitVector
public import Proofs.Beal.VariableOrbitUnitSupport
public import Proofs.Beal.VariableOrbitSymbolDetect
public import Proofs.Beal.VariableOrbitSymbolProjector
import Mathlib.Tactic

/-! # Detection by a projected sum of unit symbols

The tame scalar on the rows is the product of the cyclotomic exponent
and the desired multiplier on the second power class. Uniqueness in
the supported eigenspace allows one local evaluation to detect all
solutions of the same cyclic difference equation.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUnitCriterion
open NumberField VariableCover VariableExclusion VariableLocalization
open VariableOrbitSevenVirtual (Away)
open VariableOrbitSymbolAction (act)
open VariableOrbitSymbolKummer (Represents)
open VariableOrbitSymbolDetect VariableOrbitSymbolTower VariableOrbitSymbolProjector
open VariableSplitSymbolCochain VariableOrbitSymbolRestriction VariableSplitCocycle
open VariableOrbitUnitTarget (Argument)
open VariableOrbitPairFields (supported)
open VariableOrbitBranchAction (cl)
open VariableOrbitInflation (extUnit)
open VariableOrbitCubicTransfer (Detects)
noncomputable section
set_option maxHeartbeats 1200000

variable {L : Type*} [Field L] [NumberField L]

def Unique (p q : ℕ) (S J τ : L ≃+* L) (b : ℕ) : Prop :=
  ∀ {w v : Lˣ}, Away p q w → Away p q v →
    act q J (powerClass q w)=(powerClass q w)⁻¹ →
    act q J (powerClass q v)=(powerClass q v)⁻¹ →
    act q S (powerClass q w)=powerClass q w ^ b →
    act q S (powerClass q v)=powerClass q v ^ b →
    act q τ (powerClass q w)/powerClass q w = act q τ (powerClass q v)/powerClass q v →
    powerClass q w=powerClass q v

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (2:ZMod q)]
    {E M : Type*} [Field E] [Field M] [NumberField E] [NumberField M]
    [IsCyclotomicExtension {p*q} ℚ E]
    [Algebra E L] [IsGalois E L] [Algebra E M] [Algebra L M] [IsScalarTower E L M]
    [IsGalois L M]

theorem obstruction
    {z : E} (hz : IsPrimitiveRoot z p) {σ : E ≃+* E} (fixz : σ z=z)
    {S J : L ≃+* L} (lift : ∀ x, S (algebraMap E L x) = algebraMap E L (σ x))
    {τ : Gal(L/E)} (gen : ∀ g, g ∈ Subgroup.zpowers τ)
    {b : ℕ} (hb : (b:ZMod q) ≠ 1) (uniq : Unique p q S J τ.toRingEquiv b)
    {t : Gal(M/E)} (liftτ : ∀ x, t (algebraMap L M x) = algebraMap L M (τ x))
    {ξ : M} (prim : IsPrimitiveRoot ξ q) (fixξ : ∀ g : Gal(M/E), g ξ = ξ)
    {T η : Gal(M/E) → ZMod q} {u : L} (hu : u ≠ 0)
    (rotate : algebraMap L M (τ u) = ξ * algebraMap L M u)
    (root : ∀ g, g (algebraMap L M u) = ξ^(T g).val * algebraMap L M u)
    {y : Eˣ} (hy : Represents ξ η y) (ay : Away p q (extUnit E L y))
    {I : Type*} [Fintype I] {α β γ : I → M}
    (D : ∀ i, Data q Gal(M/E) ξ (α i) (β i) (γ i)) (a : I → ZMod q)
    (arg : ∀ i, Argument p q (α i ^ q))
    (boundary : ∀ g t, ∑ i, a i * wedge (D i).m (D i).n g t = wedge T η g t)
    {s j' : M ≃+* M}
    (es : ∀ x, s (algebraMap L M x) = algebraMap L M (S x))
    (ej : ∀ x, j' (algebraMap L M x) = algebraMap L M (J x))
    {k : ℕ} {r : ZMod q} (sξ : s ξ = ξ^k) (jξ : j' ξ = ξ)
    (nk : (k:ZMod q) ≠ 0) (coef : (k:ZMod q)*b=r)
    (os : Orbit s r α β a) (oj : Orbit j' (-1) α β a)
    {K Ω : Type*} [Field K] [Field Ω]
    (f : L →+* K) (i : K →+* Ω) (m : M →+* Ω)
    (ex : ∀ z, m (algebraMap L M z) = i (f z))
    (g : Gal(M/L)) (lifts : ∀ a b, m a = i b → g a = a) (nz : sum D a (lower E L M g) ≠ 0) :
    Detects (G:=PowerClasses q L) (F:=PowerClasses q K)
      (act q τ.toRingEquiv) (act q J) (act q S) (powerMap q f)
      (· ∈ supported p q L) b (cl q (algebraMap E L) y) := by
  obtain ⟨x,hx,eq⟩ := from_boundary liftτ prim fixξ hu rotate root hy (defect D a boundary)
  have wt := twist es prim sξ hx nk coef (projected sξ es D os)
  have sg := sign ej prim jξ hx (by
    intro t
    simpa only [Nat.cast_one,one_pow,one_mul,neg_one_mul] using
      projected (show j' ξ=ξ^1 by rw [jξ,pow_one]) ej D oj t)
  have hd : act q τ.toRingEquiv (powerClass q x) / powerClass q x ∈ supported p q L :=
    ⟨_,eq.symm,ay⟩
  have good : Away p q x := by
    intro v hp
    by_cases hv : (q:𝓞 L) ∈ v.asIdeal
    · exact VariableOrbitUnitVector.value hz fixz lift gen hb wt hd v hp hv
    exact VariableOrbitUnitSupport.weighted D a arg hx v hp hv
  rintro _ ⟨w,rfl,hw⟩ nw tw same
  rw [uniq hw good nw sg tw wt (same.trans eq.symm)]
  exact local_ne prim hx f i m ex g (fixξ (lower E L M g)) lifts (neg_ne_zero.mpr nz)

#print axioms obstruction
end
end Proofs.Beal.VariableOrbitUnitCriterion
