module

public import Proofs.Beal.VariableOrbitRankShiftInputs
import Mathlib.Tactic

/-! # One shifted axis point read at all split places -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinAxis
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 9400

open NumberField VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableCusp
open VariableOrbitProjectAxisNormalize (t)
open VariableAwayJointDisk (beta beta_neg)
open VariableOrbitRayCurve (tame_beta)
open VariableOrbitRankShiftPoints (pair)
open VariableOrbitRankShiftDigits (moments shift0)
open VariableOrbitRayOrbitSum (phase primitive)
open VariableOrbitRankPositiveGroup (source)
open VariableOrbitRankShiftInputs (member)
open VariableOrbitRankPositiveData (data)
open VariableOrbitRankQuotient (proj)
open VariableOrbitRankNegativePlaces (f branch char)
open VariableOrbitRankAxis (value)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    (odd : Odd q) {a b : ℤ} {j : ZMod p} {y : B}
    [ho : Fact (Odd q)]
    {M : Type}
    [Field M] [Finite M] [CharP M q] {w : ZMod q} (hw : IsPrimitiveRoot w p) (i : ZMod q →+* M)
    {m : ℕ} {r : ℤ}
local notation "δ" => (2-(v+v⁻¹))
local notation "β₀" => beta E h hv Branch.axis

variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    [IsDedekindDomain (Cover q (beta E h hv .axis ^ 2))]
    (ne : beta E h hv .axis ≠ 0)
    [∀ u : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i u (beta E h hv .axis))^2))]
local notation "hj" => beta_neg E h hv Branch.axis
local notation "hs" => tame_beta E h hv Branch.axis gen
local notation "U" => (ZMod p)ˣ
local notation "hu" => fun u : U => primitive hw (Units.ne_zero u)
local notation "f₀" => f E h hw i
local notation "χ" => char E h hw i ne
local notation "br" => branch E h hw i (β:=β₀)
local notation "d" => data E h hw i gen ne hj hs
local notation "ψ" => VariableOrbitRankPositiveRead.read E h hw i ne

theorem roots (solves : VariableSplitSamples.Solves q i)
    (unit : ¬(q:ℤ)∣a) (pos : 1 ≤ m) (power : b=(q:ℤ)^(m+1)*r)
    (eq : y^q=1-δ*t a b v j*(1-t a b v j)) :
    ∃ x y, (d).loc x=y^(q^m) ∧ ∀ u : U, VariableOrbitRankReads.Records q (ρ q M) (incl q M)
      (proj (χ u (br u))) i (i (shift0 h odd ((hu) u))) ((ψ) y u)
      (VariableOrbitRankDigit.digit q (shift0 h odd ((hu) u)) (moments h odd ((hu) u) 0)
        (∑ j ∈ Finset.range (q/2), moments h odd ((hu) u) j) ((r:ZMod q)/a * value (phase w (u:ZMod p)) j)) := by
  let x : source E h gen hj hs := ⟨pair E h hv odd eq, member E h hv odd gen eq⟩
  have ex := VariableOrbitRankShiftDepth.combined E h hv odd hw i ne solves unit pos power eq
  unfold VariableOrbitRankShiftDigits.Signal at ex
  choose z s hz hr hp' using ex
  refine ⟨x,fun t => proj (br t) (z t),?_,fun u => ⟨χ u (z u),s u,rfl,hr u,?_⟩⟩
  · funext t
    change proj (br t) (classMap q (f₀ t) (map_pow (f₀ t) β₀ 2) (pair E h hv odd eq)) =
      (proj (br t) (z t))^(q^m)
    rw [hz t,map_pow]
  · have e := hp' u
    rw [ZMod.pow_card] at e
    exact e

#print axioms roots

end
end Proofs.Beal.VariableOrbitTwinAxis
