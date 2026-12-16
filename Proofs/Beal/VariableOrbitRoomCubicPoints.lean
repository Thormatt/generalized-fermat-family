module

public import Proofs.Beal.VariableOrbitRoomCubicFour
public import Proofs.Beal.VariableOrbitShiftDivision
import Mathlib.Tactic

/-! # Signed cubic reading of a row of four pairs of points at triple depth -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicPoints
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8400

open Finset VariableOrbitRankDigit VariableSplitSamples
open VariableCusp VariableCharacter VariableCover VariableSplitLocal
open VariableOrbitRoomCubicConstants (profile)
open VariableOrbitRoomCubicSign (posNeg)
open VariableOrbitShiftDivision (match_point)

variable {R L : Type*} [CommRing R] [Field L] {π : R →+* L}
    {q g m : ℕ} {x d : R} (D : Disk q π x d)
    {k : Type*} [Field k] [CharZero k] {ι : R →+* k}
    [Fact q.Prime] [CharP L q] [Finite L]
    {K : Type*} [Field K] [Finite K] [CharP K q] {incl : K →+* L}
    [IsAdicComplete (Ideal.span {(q:R)}) R]
    {δ₀ : K} {δ : R} {A₀ B₀ : k}
    {A B A' B' : Fin 4 → k} {v w s s' u : Fin 4 → R}
    [IsDomain R] [CharZero R] [IsDedekindDomain (Cover q (ι d))]
    [Fact (Odd q)] [Algebra (ZMod q) K] {γ E a : K}

theorem point (hg : 2*g+1=q) (pos : 0<g) (hι : Function.Injective ι)
    (hm : 1 ≤ m) (solves : Solves q incl) (hγ : π D.γ = incl γ) (hE : π D.E = incl E)
    (hδ : π δ = incl δ₀) (nd : π δ≠0) (three : (3:L)≠0)
    (ref : A₀^q=B₀^2-ι d) (a₀ : A₀=ι δ) (b₀ : B₀=(ι δ)^(g+1)/2)
    (curve : ∀ e, A e ^ q = (B e)^2-ι d) (ax : ∀ e, A e=ι (δ*v e))
    (b : ∀ e, B e=B₀*(1-2*ι (s e))) (zero : ∀ e, π (s e)=0)
    (curve' : ∀ e, A' e ^ q = (B' e)^2-ι d) (a' : ∀ e, A' e=ι (δ*w e))
    (b' : ∀ e, B' e=B₀*(1-2*ι (s' e))) (zero' : ∀ e, π (s' e)=0)
    (pair : ∀ e, VariableOrbitRoomCubicPair.Pair π ((q:R)^m) 1 (u e)
      ((π (u e))^2/2) ((π (u e))^3/6) (v e) (w e))
    (linear : u 0 + u 1 - u 2 - u 3 = 0)
    (third : π (u 0)^3 + π (u 1)^3 - π (u 2)^3 - π (u 3)^3 = incl a) :
    ∃ (U : ClassGroup (Cover q (ι d))) (y : L),
      posNeg (fun e => pointIdealClass (A e) (B e) (curve e) /
        pointIdealClass (A' e) (B' e) (curve' e)) = U^(q^(3*m):ℕ) ∧
      Reads q π ι (VariableSplitSigned.signedCharacter q (D.beta_square ι) (D.beta_ne hι) U) y ∧
      push q (incl (shift q E)) y =
        2 * incl (digit q (shift q E) (profile q g γ δ₀ 0)
          (∑ j ∈ range g, profile q g γ δ₀ j) a) := by
  have hd := D.origin_dvd ⟨g,hg.symm⟩
  obtain ⟨S,hs,hr⟩ := exists_branch_root hg D.kernel hd
  obtain ⟨l,P,t,t',rl,rA,reps,reps',at₀⟩ := VariableOrbitRoomCubicFour.four
    D hg hι hs hr hm hδ nd three ref a₀ b₀ curve ax b zero curve' a' b' zero' pair
  have eq : (fun e => pointIdealClass (A e) (B e) (curve e) /
        pointIdealClass (A' e) (B' e) (curve' e)) =
      fun e => pointClass hι hs (t e) / pointClass hι hs (t' e) := by
    funext e
    rw [match_point hι hs (curve e) (reps e),match_point hι hs (curve' e) (reps' e)]
  rw [eq]
  exact VariableOrbitRoomCubicRow.division D hg pos hι hs hr hm three at₀
    linear third rl rA solves hγ hE

#print axioms point

end
end Proofs.Beal.VariableOrbitRoomCubicPoints
