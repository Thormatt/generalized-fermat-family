module

public import Proofs.Beal.VariableOrbitRankDivision
public import Proofs.Beal.VariableOrbitShiftDivision
import Mathlib.Tactic

/-! # A common local reading for translated points

The reference ordinate fixes the sign of the tangent. Both the initial
coordinate and the sum of the coordinates depend only on the disk and
the reference. This leaves the varying first-order displacement as the
input of one linear map. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankPoint
noncomputable section

open Finset VariableOrbitRankDigit VariableSplitSamples
open VariableCusp VariableCharacter VariableCover VariableSplitLocal
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500

variable {K : Type*} [Field K]

def profile (g : ℕ) (γ δ : K) : ℕ → K :=
  transport γ (axisTarget g δ (-(γ^2)))

variable {R L : Type*} [CommRing R] [Field L] {π : R →+* L}
    {q g m : ℕ} {x d : R} (D : Disk q π x d)
    {k : Type*} [Field k] [CharZero k] {ι : R →+* k}
    [Fact q.Prime] [CharP L q] {incl : K →+* L} {γ E a δ₀ : K}
    {δ u c s : R} {A B A₀ B₀ : k}

omit [Fact q.Prime] in
theorem first (hg : 2*g+1=q) (hι : Function.Injective ι)
    (hγ : π D.γ = incl γ) (hδ : π δ = incl δ₀) (nd : π δ≠0)
    (ref : A₀^q=B₀^2-ι d) (a₀ : A₀=ι δ) (b₀ : B₀=(ι δ)^(g+1)/2) :
    profile g γ δ₀ 0 ≠ 0 := by
  have ne : γ ≠ 0 := (map_ne_zero incl).mp (hγ ▸ D.nonzero)
  have nδ : δ₀ ≠ 0 := (map_ne_zero incl).mp (hδ ▸ nd)
  have eq : (δ^(g+1))^2 = 4*(δ^q+d) := by
    apply hι
    rw [a₀,b₀] at ref
    simp only [map_mul,map_add,map_pow,map_ofNat]
    linear_combination -4*ref
  have nz : δ₀ ≠ -(γ^2) := by
    intro e
    have ex : π δ = π x := by rw [D.residue,hγ,hδ,e,map_neg,map_pow]
    have z := congrArg π eq
    rw [map_mul,map_add,map_pow,map_pow,map_pow,ex,
      ←map_pow π x q,←map_add, (D.kernel _).mpr (D.origin_dvd ⟨g,hg.symm⟩),
      mul_zero] at z
    have nx : π x ≠ 0 := ex ▸ nd
    exact pow_ne_zero _ (pow_ne_zero _ nx) z
  exact mul_ne_zero (pow_ne_zero _ ne)
    (div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr nz)) (pow_ne_zero _ nδ))

variable [IsDomain R] [CharZero R] [IsAdicComplete (Ideal.span {(q:R)}) R]
    [IsDedekindDomain (Cover q (ι d))] [Fact (Odd q)]
    [Finite K] [CharP K q] [Algebra (ZMod q) K] [Finite L]

theorem point (hg : 2*g+1=q) (pos : 0<g) (hι : Function.Injective ι)
    (hm : 1 ≤ m) (solves : Solves q incl) (hγ : π D.γ = incl γ) (hE : π D.E = incl E)
    (hδ : π δ = incl δ₀) (nd : π δ≠0) (hc : π c = incl a)
    (depth : u^q=1-δ*(q:R)^(m+1)*c) (zero : π s=0)
    (curve : A^q=B^2-ι d) (ref : A₀^q=B₀^2-ι d)
    (ax : A=ι (δ*u)) (a₀ : A₀=ι δ) (b₀ : B₀=(ι δ)^(g+1)/2)
    (by' : B=B₀*(1-2*ι s)) :
    ∃ (U : ClassGroup (Cover q (ι d))) (y : L),
      pointIdealClass A B curve / pointIdealClass A₀ B₀ ref = U^(q^m:ℕ) ∧
      Reads q π ι (VariableSplitSigned.signedCharacter q (D.beta_square ι) (D.beta_ne hι) U) y ∧
      push q (incl (shift q E)) y =
        2 * incl (digit q (shift q E) (profile g γ δ₀ 0) (∑ j ∈ range g, profile g γ δ₀ j) a) := by
  have hd := D.origin_dvd ⟨g,hg.symm⟩
  obtain ⟨S,hs,hr⟩ := exists_branch_root hg D.kernel hd
  obtain ⟨t,t₀,r,diff,mom,rep,rep₀⟩ := VariableOrbitShiftMoments.coordinates hg pos D.onto
    D.kernel hd hs hr hι nd depth zero curve ref ax a₀ b₀ by'
  have h (j : ℕ) (hj : j<g) : π r * π t₀^(2*j) = incl (a*axisTarget g δ₀ (-(γ^2)) j) := by
    rw [mom j hj,hc,hδ,D.residue,hγ]
    simp only [axisTarget,map_mul,map_div₀,map_pow,map_sub,map_neg]
  rw [VariableOrbitShiftDivision.match_point hι hs curve rep,
    VariableOrbitShiftDivision.match_point hι hs ref rep₀]
  exact VariableOrbitRankDivision.division D hg pos hι hs hr hm diff solves hγ hE h

#print axioms first
#print axioms point
end
end Proofs.Beal.VariableOrbitRankPoint
