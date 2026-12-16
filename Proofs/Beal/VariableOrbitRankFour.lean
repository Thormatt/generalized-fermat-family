module

public import Proofs.Beal.VariableOrbitRankObstruction
public import Proofs.Beal.VariableOrbitRankProjection
import Mathlib.Tactic

/-! # Four independent readings force more than q mixed classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankFour
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableClassAction (action)
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitWittInclude (ext)
open VariableOrbitProjectZero (Virtual)
open VariableOrbitRankInvolutions (τ)
open VariableOrbitRankSplit (both plus minus direct dual)
open scoped Classical IsMulCommutative
set_option maxHeartbeats 3500000
set_option maxRecDepth 8500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q]
    (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (i : K →+* M)
local notation "θ" => VariableAwayFields.j E h
local notation "τ₀" => powerMap q (RingEquiv.toRingHom (τ E h))
open VariableOrbitRankRadical (localMap group)
open VariableOrbitRayAuxArtin (Laws)
variable [ho : Fact (Odd q)]


open VariableOrbitRankEligible (Data)
open VariableOrbitRankGlobal (Division)
open VariableOrbitRankFiltration (F W)
open VariableOrbitRankCyclotomic (mixed)
open VariableOrbitRayTame (gal)
open VariableSplitThirdChain (D)
variable {G J L C A : Type*} [CommGroup G] [CommGroup J] [CommGroup L] [CommGroup C] [CommGroup A]
  {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
  (d : Data G J L C (PowerClasses q E) ((ZMod p)ˣ → PowerClasses q (T q M)))
local notation "σ₀" => AlgEquiv.toRingEquiv (gal h E gen)

open VariableOrbitRankSpecialize (Geometry)
variable (laws : Laws) (geo : Geometry E h hw i gen d) (ψ : L →* A)
  (inj : Function.Injective (fun y : L => y^q))
  (ker : ∀ x, d.red x=1 → ∃ z, x=z^q)
  (zero : ∀ x, ψ (d.loc x)=1) (ann : ∀ y, ψ y ^ q=1)
  (rank : Nat.card (mixed E h) ≤ q)

open VariableCusp (Reads)
open VariableOrbitRankReads (Records)
open VariableOrbitRankDigit (digit)
variable {m : ℕ}

def Realized {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [CharP K q] [Algebra (ZMod q) K]
    (loc : G →* L) (ψ : L →* A) (m : ℕ) (v : Fin 4 → K) : Prop :=
  ∃ (R k P Y : Type) (_ : CommRing R) (_ : Field k) (_ : Field P) (_ : CharP P q)
    (_ : CommGroup Y) (π : R →+* P) (ι : R →+* k) (η : PowerClasses q k →* Y) (j : K →+* P)
    (s : P) (t : PowerClasses q k) (s₀ B Z : K) (r : A →* Y),
    (2:P)≠0 ∧ Reads q π ι t (2*s) ∧ (∀ u, η u=1 → ∃ n : ℤ, u=t^n) ∧
    (∀ y, Reads q π ι 1 y → y=0) ∧ s₀≠0 ∧ B≠0 ∧
    ∀ l, ∃ x y, loc x=y^(q^m) ∧ Records q π ι η j s (r (ψ y)) (digit q s₀ B Z (v l))

theorem lower {q : ℕ} [hq : Fact q.Prime] {K : Type} [Field K] [CharP K q]
    [Algebra (ZMod q) K] (loc : G →* L)
    [Finite (W q loc ψ m)] {v : Fin 4 → K} (ind : LinearIndependent (ZMod q) v)
    (f : Realized (q:=q) loc ψ m v) : q^3 ≤ Nat.card (W q loc ψ m) := by
  obtain ⟨R,k,P,Y,cr,fk,fp,cp,cy,π,ι,η,j,s,t,s₀,B,Z,r,two,ht,kt,det,ns,nb,roots⟩ := f
  have b := VariableOrbitRankImage.card (i:=j) (r.comp (W q loc ψ m).subtype) two ht kt det ns nb Z ind
  rw [Fintype.card_fin,show q^4=q*q^3 by ring] at b
  refine Nat.le_of_mul_le_mul_left (b ?_) hq.out.pos
  intro l
  obtain ⟨x,y,e,h⟩ := roots l
  exact ⟨⟨ψ y,x,y,rfl,e⟩,h⟩

include ord laws geo inj ker zero ann rank

theorem obstruction {v : Fin 4 → K} (ind : LinearIndependent (ZMod q) v)
    (f : Realized (q:=q) d.loc ψ m v) : False := by
  obtain ⟨fin,le⟩ := VariableOrbitRankObstruction.endpoint E h hw ord i gen d laws geo ψ
    inj ker zero ann rank m
  exact le.not_ge (lower ψ d.loc ind f)

#print axioms lower
#print axioms obstruction

end
end Proofs.Beal.VariableOrbitRankFour
