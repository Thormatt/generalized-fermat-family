module

public import Proofs.Beal.VariableOrbitRankShiftPoints
public import Proofs.Beal.VariableOrbitRankPoint
public import Proofs.Beal.VariableOrbitRankAxis
import Mathlib.Tactic

/-! # A shifted class and its untraced signed digit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankShiftDigits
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
open VariableOrbitRankPoint (profile)
open VariableOrbitRankShiftPoints (piece shifted center)
open VariableOrbitRankDigit (digit push)
open VariableOrbitRayOrbitSum (phase)
open VariableSplitWitt (disk)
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

local notation "hi" => IsPrimitiveRoot.map_of_injective hw (RingHom.injective i)
local notation "F₀" => VariableAwayAssembly.f E h hi
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "π" => ρ q M
local notation "ι" => incl q M
local notation "d" => localReal E h hv hi (VariableRealFactor.delta hv)

def shift0 : K := shift q (ρ q K (disk h .axis odd hw).E)
def moments : ℕ → K := profile (q/2) (ρ q K (disk h .axis odd hw).γ) (2-(w^q+(w^q)⁻¹))

def Signal {J : Type} [CommGroup J] (χ : J →* PowerClasses q (T q M)) (x : J)
    (m : ℕ) (a : K) : Prop :=
  ∃ (u : J) (z : M), x=u^(q^m) ∧ Reads q π ι (χ u) z ∧
    push q (i (shift0 h odd hw)) z =
      2 * i (digit q (shift0 h odd hw) (moments h odd hw 0)
        (∑ j ∈ Finset.range (q/2), moments h odd hw j) a)

omit ho in
theorem multiply {J : Type} [CommGroup J] (χ : J →* PowerClasses q (T q M)) {x y : J}
    {c b : K} (hx : Signal h odd hw i χ x m c) (hy : Signal h odd hw i χ y m b) :
    Signal h odd hw i χ (x*y) m (c+b) := by
  obtain ⟨u,r,hx,hr,er⟩ := hx
  obtain ⟨v,s,hy,hs,es⟩ := hy
  refine ⟨u*v,r+s,by rw [hx,hy,mul_pow],by rw [map_mul]; exact hr.mul hs,?_⟩
  rw [map_add,er,es,←mul_add,←map_add,←map_add]

omit ho [Algebra (ZMod q) K] in
theorem gamma :
    π (disk h .axis odd hi).γ = i (ρ q K (disk h .axis odd hw).γ) := by
  change π (VariableWittDisk.gamma p q .axis (i w)) =
    π (WittVector.map i (VariableWittDisk.gamma p q .axis w))
  rw [VariableSplitWitt.map_gamma .axis odd hw]

include E hv i
omit ho [Algebra (ZMod q) K] in
theorem first : moments h odd hw 0≠0 := by
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := odd; omega
  have nd : π d≠0 := away_delta_residue hv h.ne _ _
  have hd : π d=i (2-(w^q+(w^q)⁻¹)) := by
    rw [VariableSplitWittDisk.delta_residue,map_sub,map_ofNat,map_add,map_inv₀,map_pow]
  have cv : (F₀ (φ δ))^q=(F₀ (φ θ))^2 - localCurve p q .axis (i w) := by
    rw [←map_pow,center E h hv odd,map_sub,map_pow,map_pow,sign E h hv .axis odd hi,localSquare]
  have cx : F₀ (φ δ)=ι d := VariableOrbitShiftChart.image E h hv hi
  have cy : F₀ (φ θ)=(ι d)^(q/2+1)/2 := by
    rw [Branch.scale,map_div₀,map_pow,map_ofNat,map_div₀,map_pow,map_ofNat,cx,
      show (q-1)/2=q/2 by omega]
  exact VariableOrbitRankPoint.first (disk h .axis odd hi) hg (incl_injective q M)
    (gamma h odd hw i) hd nd cv cx cy

theorem local_point (solves : VariableSplitSamples.Solves q i)
    (unit : ¬ (q:ℤ) ∣ a) (pos : 1 ≤ m) (power : b=(q:ℤ)^(m+1)*r)
    (eq : y^q=1-δ*t a b v j*(1-t a b v j))
    {c β : T q M} [IsDedekindDomain (Cover q c)]
    (dc : c=localCurve p q .axis (i w)) (db : β=localBeta h .axis odd hi)
    (hb : β^2=c) (ne : β≠0)
    (cv : (F₀ (φ (δ*y)))^q=(F₀ (φ (ord q a b v j)))^2-c)
    (ref : (F₀ (φ δ))^q=(F₀ (φ θ))^2-c) :
    Signal h odd hw i (signedCharacter q hb ne)
      (pointIdealClass _ _ cv / pointIdealClass _ _ ref) m ((r:K)/a * phase w j ^ q) := by
  subst c β
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := odd;omega
  have posg : 0<q/2 := by have := hq.out.two_le;omega
  obtain ⟨u,s,z,eu,es,zero,depth,rc⟩ :=
    VariableOrbitShiftChart.lift E h hv odd hi unit power eq
  have nd : π d≠0 := away_delta_residue hv h.ne _ _
  have hd : π d=i (2-(w^q+(w^q)⁻¹)) := by
    rw [VariableSplitWittDisk.delta_residue,map_sub,map_ofNat,map_add,map_inv₀,map_pow]
  have hx₀ : F₀ (φ δ)=ι d := VariableOrbitShiftChart.image E h hv hi
  have hx : F₀ (φ (δ*y))=ι (d*u) := by rw [map_mul φ,map_mul F₀,hx₀,map_mul,eu]
  have hy₀ : F₀ (φ θ)=(ι d)^(q/2+1)/2 := by
    rw [Branch.scale,map_div₀,map_pow,map_ofNat,map_div₀,map_pow,map_ofNat,hx₀,
      show (q-1)/2=q/2 by omega]
  have hy : F₀ (φ (ord q a b v j))=F₀ (φ θ)*(1-2*ι s) := by
    simp only [ord,es,map_mul,map_sub,map_one,map_ofNat]
  have hz : π z=i ((r:K)/a * phase w j ^ q) := by
    rw [rc]; simp only [phase,map_mul,map_div₀,map_intCast,map_pow]
  exact VariableOrbitRankPoint.point (disk h .axis odd hi) hg posg (incl_injective q M)
    pos solves (gamma h odd hw i) (VariableSplitWitt.map_residue h .axis odd hw i).symm
    hd nd hz depth zero cv ref hx hx₀ hy₀ hy

variable [IsDedekindDomain (Cover q (beta E h hv .axis ^ 2))]

theorem single (solves : VariableSplitSamples.Solves q i)
    (unit : ¬ (q:ℤ) ∣ a) (pos : 1 ≤ m) (power : b=(q:ℤ)^(m+1)*r)
    (eq : y^q=1-δ*t a b v j*(1-t a b v j))
    (f : E →+* T q M) (ef : f=F₀) [IsDedekindDomain (Cover q ((f β₀)^2))]
    (ne : f β₀≠0) :
    Signal h odd hw i (signedCharacter q (β:=f β₀) rfl ne)
      (classMap q f (map_pow f β₀ 2) (piece E h hv odd eq)) m ((r:K)/a * phase w j ^ q) := by
  subst f
  have step {x z : E} (cv : x^q=z^2-β₀^2) :
      F₀ x ^ q=F₀ z ^ 2-(F₀ β₀)^2 := by rw [←map_pow,cv,map_sub,map_pow,map_pow]
  have pt := shifted E h hv odd eq
  have ref := center E h hv odd
  unfold VariableOrbitRankShiftPoints.piece
  rw [map_div,point_class_map q F₀ _ _ _ pt _ _ (step pt) rfl rfl,
    point_class_map q F₀ _ _ _ ref _ _ (step ref) rfl rfl]
  exact local_point E h hv odd hw i solves unit pos power eq
    ((congrArg (·^2) (sign E h hv .axis odd hi)).trans (localSquare h .axis odd hi))
    (sign E h hv .axis odd hi) rfl ne (step pt) (step ref)

#print axioms first
#print axioms multiply
#print axioms local_point
#print axioms single

end
end Proofs.Beal.VariableOrbitRankShiftDigits
