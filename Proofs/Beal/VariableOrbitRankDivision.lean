module

public import Proofs.Beal.VariableOrbitRayDegree
public import Proofs.Beal.VariableOrbitRankDigit
public import Proofs.Beal.VariableSplitLocal
import Mathlib.Tactic

/-! # Exact division with the full signed reading

Compute a division point and record the signed digit after the additive
map killing the branch line. The normalized multiplier can be any element
of the small residue field. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankDivision
open Finset VariableOrbitRankDigit Polynomial VariableCusp VariableCover VariableCharacter VariableSplitSamples
open VariableSplitLocal VariableOrbitRayDegree
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800

variable {R L : Type*} [CommRing R] [Field L] {π : R →+* L}
variable {q g m : ℕ} {x d : R}

variable (D : Disk q π x d) {k : Type*} [Field k] {ι : R →+* k}

variable [CharP L q]
variable [Fact q.Prime] [CharZero k] [IsDomain R] [CharZero R]
    [IsAdicComplete (Ideal.span {(q:R)}) R] [IsDedekindDomain (Cover q (ι d))]
    {S : R → R}

variable [Fact (Odd q)]

variable {K : Type*} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] [Finite L] {incl : K →+* L} {γ E a : K}
    {v : ℕ → K} {t t₀ r : R}

theorem division (hg : 2*g+1=q) (hgpos : 0<g) (hι : Function.Injective ι)
    (hs : ∀ y, (S y)^2 = (radicand q x d).eval y)
    (hr : ∀ y, (q:R) ∣ S y - 1)
    (hm : 1 ≤ m) (diff : t-t₀=(q:R)^m*r)
    (solves : Solves q incl) (hγ : π D.γ = incl γ) (hE : π D.E = incl E)
    (mom : ∀ j < g, π r * π t₀^(2*j) = incl (a * v j)) :
    ∃ (U : ClassGroup (Cover q (ι d))) (b : L),
      pointClass hι hs t / pointClass hι hs t₀ = U^(q^m:ℕ) ∧
      Reads q π ι (VariableSplitSigned.signedCharacter q (D.beta_square ι) (D.beta_ne hι) U) b ∧
      push q (incl (shift q E)) b =
        2 * incl (digit q (shift q E) (transport γ v 0) (∑ j ∈ range g, transport γ v j) a) := by
  classical
  let : Fintype L := Fintype.ofFinite _
  have nz : γ ≠ 0 := (map_ne_zero incl).mp (hγ ▸ D.nonzero)
  have origin : π x = -(incl γ)^2 := by rw [D.residue,hγ]
  obtain ⟨s,w,b,ss,sm,inj,sb,_⟩ := prepare solves hg D.onto nz origin v a
  obtain ⟨U,e,read⟩ := VariableSplitDivision.division hg hgpos D.onto D.kernel
    (D.origin_dvd ⟨g,hg.symm⟩) hι hs hr s w b inj hm diff
    (fun j hj => (sm j hj).trans (mom j hj).symm)
    (VariableSplitSigned.signedCharacter q (D.beta_square ι) (D.beta_ne hι))
    (fun z => Safe (incl γ*z))
    (fun z => signedDigit q (incl E) (incl γ*z)) ss sb (by
      intro y safe
      rw [←hγ] at safe
      rw [←hγ,←hE]
      exact D.signed_digit hg hι hs hr y safe)
  refine ⟨U,_,e,read,?_⟩
  have moments (j : ℕ) (hj : j < q/2) :
      combine univ w (fun i => incl γ*π (s i)) (moment q j) = incl (a*transport γ v j) := by
    rw [transport_sum hg origin s w j (by omega),sm j (by omega)]
    simp only [transport,map_mul,map_pow]
    ring
  simpa only [combine,zsmul_eq_mul,show q/2=g by omega] using
    reading q incl univ w (fun i => incl γ*π (s i)) E a (transport γ v) moments

#print axioms division

end
end Proofs.Beal.VariableOrbitRankDivision
