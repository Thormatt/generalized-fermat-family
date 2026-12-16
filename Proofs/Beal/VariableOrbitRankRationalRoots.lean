module

public import Proofs.Beal.VariableOrbitRankRationalPoints
public import Proofs.Beal.VariableOrbitRankRationalNorm
public import Proofs.Beal.VariableOrbitRankRationalWitt
public import Proofs.Beal.VariableOrbitProjectTwistProfile
public import Proofs.Beal.VariableOrbitProjectEmbeddings
import Mathlib.Tactic

/-! # A common global source and all local roots on the rational curve

The Frobenius period is fixed by the order modulo p. Only the
identification of this period with the residue degree uses the
chosen field K. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRationalRoots
noncomputable section
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 8500

open NumberField VariableCover VariableLocalization VariableAmbient VariableWitt VariableIntegral
open VariableOrbitRankRationalNorm (J G L inc transport)
open VariableOrbitProjectTwistGlobal (fixed square localScale semiconj)
open VariableOrbitProjectEmbeddings (ψ)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitRayTame (gal)
open VariableOrbitRankRationalPoints (Point)
open VariableOrbitRankLeading (Reads)
open VariableOrbitRankDifference (gap)
open VariableOrbitRankRational (value)
open VariableOrbitRankRationalWitt (coeff)
open VariableOrbitProjectResidue (red)
open VariableSplitThirdChain (D)
open VariableSplitSigned (signedCharacter)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {β : E} {n : ℕ} [IsDedekindDomain (Cover q (β^2))]
    (ne : β≠0) (scale : 2*β=(p:E)^n)
local notation "l" => orderOf (q:ZMod p)
local notation "U" => (ZMod p)ˣ
local notation "θ" => RingEquiv.toRingHom (VariableAwayFields.j E h)
local notation "σ" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "sm" => small E h hw
local notation "Φ" => VariableOrbitWittInclude.ext q (frobenius K q)
local notation "A" => ClassGroup (Cover q (β^2))

def theta : A →* A := classMap q θ (square scale θ)
def tame : A →* A := classMap q σ (square scale σ)
def frob : A →* A := classMap q (ψ E h) (square scale (ψ E h))
def core := J (theta E h scale) (frob E h scale) l
def source := G (theta E h scale) (frob E h scale) l (tame E h gen scale)
def includeSource : source E h gen scale →* core E h scale :=
  inc (theta E h scale) (frob E h scale) l (tame E h gen scale)

omit ho in
theorem projected {P : A} (neg : theta E h scale P=P⁻¹) (fix : tame E h gen scale P=P) :
    D (frob E h scale) (P^2) ∈ source E h gen scale := by
  refine VariableOrbitRankRationalNorm.project _ _ _ _ ?_ ?_ ?_
  · exact VariableOrbitProjectCover.periodic (ψ E h) (square scale _)
      (VariableOrbitProjectEmbeddings.period E h rfl)
  · exact VariableOrbitProjectTwistProfile.negative scale
      (VariableOrbitProjectEmbeddings.sign E h) neg
  · exact VariableOrbitProjectTwistProfile.positive scale
      (VariableOrbitProjectEmbeddings.tame E h gen) fix

variable [∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((small E h hw t β)^2))]

def place (t : U) := classMap q Φ (square (localScale scale (sm t)) Φ)
def fiber (t : U) := L (place E h hw scale t) l
def specialize (t : U) := classMap q (sm t) (map_pow (sm t) β 2)

omit ho [Algebra (ZMod q) K] in
theorem transport_ok (t : U) :
    Function.Semiconj (specialize E h hw (β:=β) t) (frob E h scale) (place E h hw scale t) :=
  semiconj (map_pow (sm t) β 2) (square scale _) (square (localScale scale (sm t)) _)
    (VariableOrbitProjectEmbeddings.semiconj E h hw t)

omit ho [IsDedekindDomain (Cover q (β^2))] in
include ord in
theorem period (t : U) (x : ClassGroup (Cover q ((sm t β)^2))) :
    (place E h hw scale t)^[l] x=x := by
  rw [ord]
  exact VariableOrbitProjectCover.periodic Φ (square (localScale scale (sm t)) Φ)
    (VariableOrbitProjectWittFrob.period q K) x

def localize : core E h scale →* ∀ t, fiber E h hw scale t :=
  MonoidHom.pi fun t => transport (theta E h scale) (frob E h scale) l (place E h hw scale t)
    (specialize E h hw t) (transport_ok E h hw scale t)

def loc : source E h gen scale →* ∀ t, fiber E h hw scale t :=
  (localize E h hw scale).comp (includeSource E h gen scale)

def read : (∀ t, fiber E h hw scale t) →* (U → PowerClasses q (T q K)) :=
  MonoidHom.pi fun t => (signedCharacter q (β:=sm t β) rfl ((map_ne_zero (sm t)).mpr ne)).comp
    ((fiber E h hw scale t).subtype.comp (Pi.evalMonoidHom _ t))

omit ho [Algebra (ZMod q) K] in
theorem localize_apply (x : core E h scale) (t : U) :
    (localize E h hw scale x t).val = specialize E h hw t x.val := rfl

omit [Algebra (ZMod q) K] [IsDedekindDomain (Cover q (β^2))] in
theorem read_apply (y : ∀ t, fiber E h hw scale t) (t : U) :
    read E h hw ne scale y t =
      signedCharacter q (β:=sm t β) rfl ((map_ne_zero (sm t)).mpr ne) (y t).val := rfl

include ord in
theorem roots (large : 7≤q) {m : ℕ} (hm : 2≤m) {d N S : ℤ} (ns : ¬ (q:ℤ) ∣ S)
    (eq : N=(q:ℤ)^m*d) {i : ZMod p} (hi : i≠0) (pt : Point E h gen scale N S i) :
    ∃ x y, loc E h hw gen scale x=y^(q^(m-1)) ∧ ∀ t : U,
      Reads q (red q K) (1-xiOrder q K) (read E h hw ne scale y t)
        (gap q (coeff q K d S) (value w ((t:ZMod p)*i))) := by
  obtain ⟨X,point,neg,fix⟩ := pt
  let P := pointIdealClass _ _ point
  let x : source E h gen scale :=
    ⟨D (frob E h scale) (P^2),projected E h gen scale (P:=P) neg fix⟩
  have step (t : U) : ∃ y : fiber E h hw scale t, loc E h hw gen scale x t=y^(q^(m-1)) ∧
      Reads q (red q K) (1-xiOrder q K)
        (signedCharacter q (β:=sm t β) rfl ((map_ne_zero (sm t)).mpr ne) y.val)
        (gap q (coeff q K d S) (value w ((t:ZMod p)*i))) := by
    obtain ⟨u,r,e,two,b⟩ := VariableOrbitRankRationalWitt.lifts large hm E h hw ns eq hi ne point t
      (fixed (localScale scale (sm t)) Φ) (square (localScale scale (sm t)) Φ)
    obtain ⟨y,f,ey⟩ := VariableOrbitRankRationalNorm.lifted
      (theta E h scale) (frob E h scale) l (tame E h gen scale)
      (place E h hw scale t) (specialize E h hw t) (P:=P)
      (transport_ok E h hw scale t) (period E h hw ord scale t) x rfl e two
    exact ⟨y,f,by rw [ey]; exact b⟩
  choose y e digit using step
  exact ⟨x,y,funext e,digit⟩

#print axioms projected
#print axioms transport_ok
#print axioms period
#print axioms roots

end
end Proofs.Beal.VariableOrbitRankRationalRoots
