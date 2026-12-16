module

public import Proofs.Beal.VariableOrbitShiftMoments
public import Proofs.Beal.VariableOrbitRayHigher
public import Proofs.Beal.VariableOrbitRayWildWitt
import Mathlib.Tactic

/-! # Signed division for a pair of affine points over the local field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftDivision
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCusp VariableCover VariableCharacter VariableSplitSamples
open VariableSplitLocal
variable {R L : Type*} [CommRing R] [Field L] {π : R →+* L}
variable {q g m : ℕ} {x d : R}
variable (D : Disk q π x d) {k : Type*} [Field k] {ι : R →+* k}
variable [CharP L q]
variable [Fact q.Prime] [CharZero k] [IsDomain R] [CharZero R]
    [IsAdicComplete (Ideal.span {(q:R)}) R] [IsDedekindDomain (Cover q (ι d))]
    {S : R → R}
variable [Fact (Odd q)]
variable {K : Type*} [Field K] [Finite K] [Algebra (ZMod q) K] [Finite L] {incl : K →+* L} {γ E a : K}
    {v : ℕ → K} {t t₀ r : R}

omit [CharZero k] [IsDomain R] [CharZero R] [IsAdicComplete (Ideal.span {(q:R)}) R] [Fact (Odd q)] in
theorem match_point (hι : Function.Injective ι)
    (hs : ∀ y, (S y)^2 = (radicand q x d).eval y) {A B : k} (hc : A^q=B^2-ι d)
    (rep : Represents q ι (RingHom.id k) x S t (some (A,B))) :
    pointIdealClass A B hc = pointClass hι hs t := by
  obtain ⟨nt,rA,rB⟩ := rep
  change A = pointX ι x t at rA
  change B = pointY q ι S t at rB
  subst A B
  exact (pointClass_of_ne hι hs nt).symm

theorem division (hg : 2*g+1=q) (hgpos : 0<g) (hι : Function.Injective ι)
    (hs : ∀ y, (S y)^2 = (radicand q x d).eval y)
    (hr : ∀ y, (q:R) ∣ S y - 1)
    (hm : 1 ≤ m) (diff : t-t₀=(q:R)^m*r)
    (solves : Solves q incl) (hγ : π D.γ = incl γ) (hE : π D.E = incl E)
    (mom : ∀ j < g, π r * π t₀^(2*j) = incl (a * v j))
    {A B A₀ B₀ : k} (hc : A^q=B^2-ι d) (ref : A₀^q=B₀^2-ι d)
    (rep : Represents q ι (RingHom.id k) x S t (some (A,B)))
    (rep₀ : Represents q ι (RingHom.id k) x S t₀ (some (A₀,B₀))) :
    ∃ (U : ClassGroup (Cover q (ι d))) (b : L),
      pointIdealClass A B hc / pointIdealClass A₀ B₀ ref = U^(q^m:ℕ) ∧
      Reads q π ι (VariableSplitSigned.signedCharacter q (D.beta_square ι) (D.beta_ne hι) U) b ∧
      b^(Nat.card K) - b = -2*shift q (incl E)*incl (algebraMap (ZMod q) K
        (Algebra.trace (ZMod q) K (a*transport γ v 0))) := by
  rw [match_point hι hs hc rep,match_point hι hs ref rep₀]
  exact VariableOrbitRayHigher.division D hg hgpos hι hs hr hm diff solves hγ hE mom

#print axioms match_point
#print axioms division

end
end Proofs.Beal.VariableOrbitShiftDivision
