module

public import Proofs.Beal.VariableOrbitRankShiftDepth
public import Proofs.Beal.VariableOrbitRankPositiveRead
import Mathlib.Tactic

/-! # Four paired readings on the shifted axis -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankShiftInputs
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 9400

open NumberField VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableCusp VariableCharacter VariableSplitWittDisk
open VariableOrbitProjectAxisNormalize (t)
open VariableOrbitShiftPoints (ord paired)
open VariableAwayJointDisk (beta beta_square beta_neg)
open VariableOrbitRayCurve (tame_beta tame_embed)
open VariableAwayAssembly (embed)
open VariableOrbitRayTame (gal)
open VariableOrbitRankShiftPoints (pair)
open VariableOrbitRankShiftDigits (moments shift0)
open VariableOrbitRayOrbitSum (phase primitive)
open VariableOrbitRankPositiveGroup (source fixed_iff neg_square)
open VariableOrbitRankPositiveData (data)
open VariableOrbitRankQuotient (proj ModOut)
open VariableOrbitRankNegativePlaces (f branch char)
open VariableOrbitRankNegativeRead (Target)
open VariableOrbitRankAxis (value)
open VariableSplitWitt (Shift)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    (odd : Odd q) {a b : ℤ} {j : ZMod p} {y : B}
    [ho : Fact (Odd q)]
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K]
    [Field M] [Finite M] [CharP M q] {w : K} (hw : IsPrimitiveRoot w p) (i : K →+* M)
    {m : ℕ} {r : ℤ}
local notation "δ" => (2-(v+v⁻¹))
local notation "β₀" => beta E h hv Branch.axis
local notation "φ" => embed E h hv
local notation "θ" => Branch.axis.scale p q δ
local notation "τ" => RingEquiv.toRingHom (VariableAwayFields.j E h)
local notation "σ" => IsCMField.complexConj B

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
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))

omit ho in
theorem member (eq : y^q=1-δ*t a b v j*(1-t a b v j)) :
    pair E h hv odd eq ∈ source E h gen hj hs :=
  ⟨(fixed_iff E h hj _).mpr (VariableOrbitRankShiftPoints.positive E h hv odd (neg_square τ hj) eq),
    VariableOrbitRankShiftPoints.fixed E h hv odd gen (VariableOrbitRankPositiveGroup.square σ₀ hs) eq⟩

theorem roots (solves : VariableSplitSamples.Solves q i)
    (unit : ¬(q:ℤ)∣a) (pos : 1 ≤ m) (power : b=(q:ℤ)^(m+1)*r)
    (eq : y^q=1-δ*t a b v j*(1-t a b v j)) (u:U) (off : (phase w (u:ZMod p))^q=w) :
    ∃ x y, (d).loc x=y^(q^m) ∧ VariableOrbitRankReads.Records q (ρ q M) (incl q M)
      (proj (χ u (br u))) i (i (shift0 h odd ((hu) u))) ((ψ) y u)
      (VariableOrbitRankDigit.digit q (shift0 h odd ((hu) u)) (moments h odd ((hu) u) 0)
        (∑ j ∈ Finset.range (q/2), moments h odd ((hu) u) j) ((r:K)/a * value w j)) := by
  let x : source E h gen hj hs := ⟨pair E h hv odd eq, member E h hv odd gen eq⟩
  have ex := VariableOrbitRankShiftDepth.combined E h hv odd hw i ne solves unit pos power eq
  unfold VariableOrbitRankShiftDigits.Signal at ex
  choose z s hz hr hp' using ex
  refine ⟨x,fun t => proj (br t) (z t),?_,χ u (z u),s u,rfl,hr u,?_⟩
  · funext t
    change proj (br t) (classMap q (f₀ t) (map_pow (f₀ t) β₀ 2) (pair E h hv odd eq)) =
      (proj (br t) (z t))^(q^m)
    rw [hz t,map_pow]
  · have e := hp' u
    rw [off] at e
    exact e

theorem inputs (solves : VariableSplitSamples.Solves q i) (big : 32<p)
    (vis : ∀ u : U, Shift h .axis odd ((hu) u))
    {k : ℕ} (ab : IsCoprime a b) (depth : (q:ℤ)^2∣b)
    (axis : VariableOrbitProjectAxisLinear.Data p q k a b v) :
    VariableOrbitRankCharts.Inputs (p:=p) (q:=q) (A:=Target E h hw i ne) w (d).loc ψ := by
  obtain ⟨unit,m,r,pos,power,nr⟩ := VariableOrbitShiftDepth.extract ab depth axis.hb
  have c : (r:K)/a≠0 := div_ne_zero ((CharP.intCast_eq_zero_iff K q r).not.mpr nr)
    ((CharP.intCast_eq_zero_iff K q a).not.mpr unit)
  obtain ⟨u,off⟩ := VariableOrbitRankShiftDepth.offset h hw
  let B₀ := moments h odd ((hu) u)
  let s₀ := shift0 h odd ((hu) u)
  have two : (2:M)≠0 := by
    obtain ⟨g,hg⟩ := odd
    exact VariableCusp.residue_two_ne hg.symm
  refine ⟨m,(r:K)/a,c,Or.inl ?_⟩
  refine ⟨W q M,T q M,M,ModOut (χ u (br u)),inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,ρ q M,incl q M,proj (χ u (br u)),i,i s₀,χ u (br u),s₀,
    B₀ 0,∑ n ∈ Finset.range (q/2),B₀ n,Pi.evalMonoidHom (fun t => ModOut (χ t (br t))) u,
    two,VariableOrbitRankShiftDepth.reading E h hv odd hw i ne u,
    VariableOrbitRankQuotient.ker (χ u (br u)),VariableSplitWitt.detect odd,vis u,
    VariableOrbitRankShiftDigits.first E h hv odd ((hu) u) i,?_⟩
  intro l
  obtain ⟨nz,j1,j2⟩ := VariableOrbitRankAxis.valid big l
  obtain ⟨_,_,y,eq⟩ := VariableOrbitProjectAxisNormalize.normalized hv axis _ nz j1 j2
  exact roots E h hv odd hw i gen ne solves unit pos power eq u off

#print axioms member
#print axioms roots
#print axioms inputs

end
end Proofs.Beal.VariableOrbitRankShiftInputs
