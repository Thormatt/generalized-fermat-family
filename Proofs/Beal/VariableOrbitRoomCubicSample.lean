module

public import Proofs.Beal.VariableOrbitRoomCubicMulti
public import Proofs.Beal.VariableOrbitRoomCubicReading
public import Proofs.Beal.VariableOrbitRankDivision
import Mathlib.Tactic

/-! # Signed reading for a single cubic combination -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicSample
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Finset VariableOrbitRankDigit Polynomial VariableCusp VariableCover VariableCharacter
open VariableSplitSamples VariableSplitLocal VariableOrbitRayDegree
open VariableOrbitRoomCubicMulti (points product equation)

variable {R L : Type*} [CommRing R] [Field L] {π : R →+* L}
variable {q g m : ℕ} {x d : R}

variable (D : Disk q π x d) {k : Type*} [Field k] {ι : R →+* k}

variable [CharP L q]
variable [Fact q.Prime] [CharZero k] [IsDomain R] [CharZero R]
    [IsAdicComplete (Ideal.span {(q:R)}) R] [IsDedekindDomain (Cover q (ι d))]
    {S : R → R}

variable [Fact (Odd q)]

variable {K : Type*} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] [Finite L] {incl : K →+* L} {γ E a : K}
    {v : ℕ → K} {t s : Fin 4 → R}

theorem division (hg : 2*g+1=q) (hgpos : 0<g) (hι : Function.Injective ι)
    (hs : ∀ y, (S y)^2 = (radicand q x d).eval y)
    (hr : ∀ y, (q:R) ∣ S y - 1)
    (hm : 1 ≤ m)
    (stamp : Marked π q (radicand q x d) (VariableOrbitRoomCubicShape.D g t s)
      (2*g+8) m (-mark g (fun j => incl (a*v j))))
    (solves : Solves q incl) (hγ : π D.γ = incl γ) (hE : π D.E = incl E) :
    ∃ (U : ClassGroup (Cover q (ι d))) (b : L),
      (∏ i, pointClass hι hs (t i) / pointClass hι hs (s i)) = U^(q^m:ℕ) ∧
      Reads q π ι (VariableSplitSigned.signedCharacter q (D.beta_square ι) (D.beta_ne hι) U) b ∧
      push q (incl (shift q E)) b =
        2 * incl (digit q (shift q E) (transport γ v 0) (∑ j ∈ range g, transport γ v j) a) := by
  classical
  let : Fintype L := Fintype.ofFinite _
  have nz : γ ≠ 0 := (map_ne_zero incl).mp (hγ ▸ D.nonzero)
  have origin : π x = -(incl γ)^2 := by rw [D.residue,hγ]
  have st : Marked π q (radicand q x d) (factors (points g t s))
      (points g t s).card m (-mark g (fun j => incl (a*v j))) := by
    rw [equation,VariableOrbitRoomCubicMulti.card]
    exact stamp
  obtain ⟨sample,w,b,ss,sm,inj,sb,_⟩ := prepare solves hg D.onto nz origin v a
  obtain ⟨U,e,read⟩ := VariableOrbitRoomCubicReading.division hg hgpos D.onto D.kernel
    (D.origin_dvd ⟨g,hg.symm⟩) hι hs hr sample w b inj hm st sm
    (VariableSplitSigned.signedCharacter q (D.beta_square ι) (D.beta_ne hι))
    (fun z => Safe (incl γ*z))
    (fun z => signedDigit q (incl E) (incl γ*z)) ss sb (by
      intro y safe
      rw [←hγ] at safe
      rw [←hγ,←hE]
      exact D.signed_digit hg hι hs hr y safe)
  rw [product g t s (pointClass_zero hι hs) (pointClass_neg hι hs hr)] at e
  refine ⟨U,_,e,read,?_⟩
  have moments (j : ℕ) (hj : j < q/2) :
      combine univ w (fun i => incl γ*π (sample i)) (moment q j) = incl (a*transport γ v j) := by
    rw [transport_sum hg origin sample w j (by omega),sm j (by omega)]
    simp only [transport,map_mul,map_pow]
    ring
  simpa only [combine,zsmul_eq_mul,show q/2=g by omega] using
    reading q incl univ w (fun i => incl γ*π (sample i)) E a (transport γ v) moments

#print axioms division

end
end Proofs.Beal.VariableOrbitRoomCubicSample
