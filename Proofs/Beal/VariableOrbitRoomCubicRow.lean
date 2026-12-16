module

public import Proofs.Beal.VariableOrbitRoomCubicSample
public import Proofs.Beal.VariableOrbitRoomCubicSigned
import Mathlib.Tactic

/-! # The full signed reading of one row at triple depth -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicRow
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Finset VariableOrbitRankDigit Polynomial VariableCusp VariableCover VariableCharacter
open VariableSplitSamples VariableSplitLocal VariableOrbitRayDegree
open VariableOrbitRoomCubicSign (posNeg pick)
open VariableOrbitRoomCubicVector (b)
open VariableOrbitRoomCubicQuadratic (At)

variable {R L : Type*} [CommRing R] [Field L] {π : R →+* L}
variable {q g m : ℕ} {x d : R}

variable (D : Disk q π x d) {k : Type*} [Field k] {ι : R →+* k}

variable [CharP L q]
variable [Fact q.Prime] [CharZero k] [IsDomain R] [CharZero R]
    [IsAdicComplete (Ideal.span {(q:R)}) R] [IsDedekindDomain (Cover q (ι d))]
    {S : R → R}

variable [Fact (Odd q)]

variable {K : Type*} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] [Finite L] {incl : K →+* L} {γ E a : K}
    {l₀ A₀ B H : K} {l A : R} {u t s : Fin 4 → R}

theorem division (hg : 2*g+1=q) (hgpos : 0<g) (hι : Function.Injective ι)
    (hs : ∀ y, (S y)^2 = (radicand q x d).eval y)
    (hr : ∀ y, (q:R) ∣ S y - 1)
    (hm : 1 ≤ m)
    (n3 : (3:L) ≠ 0)
    (at₀ : ∀ i, At π ((q:R)^m) l A (incl B) (incl H) (u i) (t i) (s i))
    (linear : u 0 + u 1 - u 2 - u 3 = 0)
    (third : π (u 0)^3 + π (u 1)^3 - π (u 2)^3 - π (u 3)^3 = incl a)
    (rl : π l = incl l₀) (rA : π A = incl A₀)
    (solves : Solves q incl) (hγ : π D.γ = incl γ) (hE : π D.E = incl E) :
    ∃ (U : ClassGroup (Cover q (ι d))) (y : L),
      posNeg (fun i => pointClass hι hs (t i) / pointClass hι hs (s i)) = U^(q^(3*m):ℕ) ∧
      Reads q π ι (VariableSplitSigned.signedCharacter q (D.beta_square ι) (D.beta_ne hι) U) y ∧
      push q (incl (shift q E)) y =
        2 * incl (digit q (shift q E) (transport γ (b g l₀ A₀ B H) 0)
          (∑ j ∈ range g, transport γ (b g l₀ A₀ B H) j) a) := by
  have stamp := VariableOrbitRoomCubicSigned.marked (G:=radicand q x d) hg hgpos
    (CharP.cast_eq_zero L q) D.onto hm n3 at₀ linear third rl rA
  obtain ⟨U,y,eq,read,push⟩ := VariableOrbitRoomCubicSample.division D hg hgpos hι hs hr
    (m:=3*m) (by omega) stamp solves hγ hE
  rw [VariableOrbitRoomCubicSign.product (pointClass hι hs) t s] at eq
  exact ⟨U,y,eq,read,push⟩

#print axioms division

end
end Proofs.Beal.VariableOrbitRoomCubicRow
