module

public import Proofs.Beal.VariableOrbitRankShiftDigits
public import Proofs.Beal.VariableOrbitRankNegativeRead
public import Proofs.Beal.VariableOrbitRankCharts
import Mathlib.Tactic

/-! # Paired inputs and visibility on the shifted axis -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankShiftDepth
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
open VariableOrbitRankShiftDigits (Signal shift0 moments)
open VariableOrbitRankNegativePlaces (Fiber Visible f branch char)
open VariableOrbitRayOrbitSum (phase primitive)
open VariableSplitWitt (Shift)
open VariableSplitSigned (signedCharacter)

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

local notation "P" => ZMod p
local notation "U" => (ZMod p)ˣ
local notation "π" => ρ q M
local notation "ι" => incl q M

omit ho [Finite K] [CharP K q] [Algebra (ZMod q) K] in
include h hw in
theorem offset : ∃ u : U, (phase w (u:P))^q=w := by
  have nz : (q:P)≠0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (hp.out.coprime_iff_not_dvd.mp
      ((Nat.coprime_primes hp.out hq.out).mpr h.ne.symm))
  refine ⟨(Units.mk0 (q:P) nz)⁻¹,?_⟩
  have e := VariableOrbitRankOrbit.move (q:=q) hw (((Units.mk0 (q:P) nz)⁻¹:U):P) 1
  rw [pow_one,pow_one,Units.val_inv_eq_inv_val,Units.val_mk0,mul_inv_cancel₀ nz,phase,
    ZMod.val_one,pow_one] at e
  exact e.symm

omit ho [Algebra (ZMod q) K] in
include odd hw in
theorem nonzero : β₀ ≠ 0 := by
  intro e
  exact localNe h .axis odd hw (by rw [←sign E h hv .axis odd hw,e,map_zero])

theorem virtuality [IsDedekindDomain (Cover q (beta E h hv .axis ^ 2))] (ne : β₀≠0) :
    VariableOrbitRankNegativeDivision.Virtuality E h ne := by
  intro x sign
  obtain ⟨y,e,v⟩ := VariableSplitGoodPrime.representative rfl ne x
  obtain ⟨u,eq,_,ord⟩ := VariableOrbitRayTop.literal E h hv .axis (c:=signedCharacter q rfl ne x)
    ⟨⟨y,e,v⟩,sign⟩
  exact ⟨u,eq,ord⟩

omit [Algebra (ZMod q) K] in
theorem generator {d β : T q M} [IsDedekindDomain (Cover q d)]
    (hd : d=localCurve p q .axis (i w))
    (hb : β=localBeta h .axis odd (hw.map_of_injective i.injective))
    (sq : β^2=d) (ne : β≠0) :
    Reads q π ι (signedCharacter q sq ne (VariableSplitStable.generator q β sq))
      (2*i (shift0 h odd hw)) := by
  subst d β
  have hh : i (shift0 h odd hw)=shift q (π (VariableSplitWitt.disk h .axis odd
      (hw.map_of_injective i.injective)).E) := by
    simp only [shift0,shift,map_sub,map_sum,map_inv₀,map_natCast,VariableSplitWitt.map_residue]
  rw [hh]
  exact VariableSplitAssembly.reads h .axis odd (hw.map_of_injective i.injective)

variable (ne : beta E h hv .axis ≠ 0)
    [∀ u : (ZMod p)ˣ, IsDedekindDomain
      (Cover q ((f E h hw i u (beta E h hv .axis))^2))]
local notation "hu" => fun u : U => primitive hw (Units.ne_zero u)
local notation "f₀" => f E h hw i
local notation "χ" => char E h hw i ne
local notation "br" => branch E h hw i (β:=β₀)

omit ho [Algebra (ZMod q) K] in
theorem extended (u : U) :
    f₀ u=VariableAwayAssembly.f E h (((hu) u).map_of_injective i.injective) :=
  RingHom.ext fun x => (VariableOrbitRayTraceBranch.compatible E h ((hu) u) i x).symm

omit [Algebra (ZMod q) K] in
theorem reading (u : U) :
    Reads q π ι (χ u (br u)) (2*i (shift0 h odd ((hu) u))) := by
  have eq : f₀ u β₀=localBeta h .axis odd (((hu) u).map_of_injective i.injective) := by
    rw [extended E h hw i u,sign E h hv .axis odd]
  exact generator h odd ((hu) u) i ((congrArg (·^2) eq).trans (localSquare h .axis odd _))
    eq rfl ((map_ne_zero (f₀ u)).mpr ne)

omit [Algebra (ZMod q) K] in
theorem visible (vis : ∀ u : U, Shift h .axis odd ((hu) u)) :
    Visible E h hw i ne := by
  intro u e
  have hit := reading E h hv odd hw i ne u
  rw [e] at hit
  have two : (2:M)≠0 := by
    obtain ⟨g,hg⟩ := odd
    exact VariableCusp.residue_two_ne hg.symm
  exact (mul_ne_zero two ((map_ne_zero i).mpr (vis u))) (VariableSplitWitt.detect odd _ hit)

variable [IsDedekindDomain (Cover q (beta E h hv .axis ^ 2))]

theorem combined (solves : VariableSplitSamples.Solves q i)
    (unit : ¬ (q:ℤ) ∣ a) (pos : 1 ≤ m) (power : b=(q:ℤ)^(m+1)*r)
    (eq : y^q=1-δ*t a b v j*(1-t a b v j)) (u : U) :
    Signal h odd ((hu) u) i (χ u)
      (classMap q (f₀ u) (map_pow (f₀ u) β₀ 2) (pair E h hv odd eq))
      m ((r:K)/a * VariableOrbitRankAxis.value (phase w (u:P)^q) j) := by
  have nb := (map_ne_zero (f₀ u)).mpr ne
  have first := VariableOrbitRankShiftDigits.single E h hv odd ((hu) u) i
    solves unit pos power eq (f₀ u) (extended E h hw i u) nb
  have second := VariableOrbitRankShiftDigits.single E h hv odd ((hu) u) i
    solves unit pos power (paired hv eq) (f₀ u) (extended E h hw i u) nb
  have out := VariableOrbitRankShiftDigits.multiply h odd ((hu) u) i (χ u) first second
  rw [VariableOrbitRankOrbit.inverse ((hu) u),inv_pow,←mul_add] at out
  rw [pair,map_mul,VariableOrbitRankAxis.value,
    show phase (phase w (u:P)^q) j = phase (phase w (u:P)) j ^ q from
      pow_right_comm _ q j.val]
  exact out

#print axioms offset
#print axioms virtuality
#print axioms visible
#print axioms combined

end
end Proofs.Beal.VariableOrbitRankShiftDepth
