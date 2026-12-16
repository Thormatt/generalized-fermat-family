module

public import Proofs.Beal.VariableOrbitShiftChart
public import Proofs.Beal.VariableOrbitShiftDiff
public import Proofs.Beal.VariableOrbitShiftDivision
import Mathlib.Tactic

/-! # Division at a single shifted point over a Witt extension -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftWitt
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f real real_compat embed f_embed integers)
open VariableAwayJointDisk (curve beta beta_square scalar)
open VariableSplitWitt (disk TestAt origin)
open VariableSplitWittDisk
open VariableOrbitProjectAxisNormalize (t)
open VariableOrbitRayOrbitSum (phase)
set_option maxHeartbeats 4400000
set_option maxRecDepth 9500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (odd : Odd q)
variable {a b D : ℤ} {m : ℕ} {j : ZMod p} {y : B}

local notation "δ" => (2-(v+v⁻¹))
local notation "ε" => Branch.axis
local notation "d₀" => curve E h hv ε
local notation "ι" => algebraMap (VariableAwayFields.k E h) E
local notation "φ" => embed E h hv

open VariableOrbitShiftDiff (Single)
variable [Fact (Odd q)]
variable {K : Type*} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p)
variable {M : Type*} [Field M] [Finite M] [CharP M q] {i : K →+* M}
variable [IsDedekindDomain (Cover q (localCurve p q .axis (i w)))]
local notation "Q" => ZMod q
local notation "hi" => hw.map_of_injective i.injective
local notation "F₀" => f E h hi
local notation "d" => localReal E h hv hi (delta hv)
local notation "π" => ρ q M
local notation "ι₀" => incl q M

theorem single (solves : VariableSplitSamples.Solves q i)
    (unit : ¬ (q:ℤ) ∣ a) (pos : 1 ≤ m) (power : b=(q:ℤ)^(m+1)*D)
    (eq : y^q=1-δ*t a b v j*(1-t a b v j))
    {X Y X₀ Y₀ : T q M}
    (cv : X^q=Y^2-localCurve p q .axis (i w))
    (ref : X₀^q=Y₀^2-localCurve p q .axis (i w))
    (x : X=F₀ (φ (δ*y))) (x₀ : X₀=F₀ (φ δ))
    (y₀ : Y₀=X₀^((q-1)/2+1)/2) (ey : Y=Y₀*(1-2*F₀ (φ (t a b v j)))) :
    Single h odd hw i ((D:Q)/(a:Q)) m j (pointIdealClass X Y cv / pointIdealClass X₀ Y₀ ref) := by
  have two := hq.out.two_le
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := odd;omega
  have big : 0<q/2 := by omega
  let A := disk h .axis odd hi
  have hd := A.origin_dvd odd
  obtain ⟨S,hs,hr⟩ := exists_branch_root hg A.kernel hd
  obtain ⟨u,s,c,eu,es,zero,depth,rc⟩ :=
    VariableOrbitShiftChart.lift E h hv odd hi unit power eq
  have nd : π d≠0 := away_delta_residue hv h.ne _ _
  have hx₀ : X₀=ι₀ d := x₀.trans (VariableOrbitShiftChart.image E h hv hi)
  have hx : X=ι₀ (d*u) := by rw [x,map_mul φ,map_mul F₀,VariableOrbitShiftChart.image,map_mul,eu]
  have hy₀ : Y₀=(ι₀ d)^(q/2+1)/2 := by rw [y₀,hx₀,show (q-1)/2=q/2 by omega]
  obtain ⟨t₁,t₀,r,diff,mom,rep,rep₀⟩ := VariableOrbitShiftMoments.coordinates hg big A.onto
    A.kernel hd hs hr (incl_injective q M) nd depth zero cv ref hx hx₀ hy₀ (by rw [ey,es])
  let a' := algebraMap Q K ((D:Q)/(a:Q))*phase w j ^ q
  have ha' : π c=i a' := by
    rw [rc];simp only [a',phase,map_mul,map_div₀,map_intCast,map_pow]
  have hγ : π A.γ = i (ρ q K (disk h .axis odd hw).γ) := by
    change π (VariableWittDisk.gamma p q .axis (i w)) =
      π (WittVector.map i (VariableWittDisk.gamma p q .axis w))
    rw [VariableSplitWitt.map_gamma .axis odd hw]
  have hE : π A.E = i (ρ q K (disk h .axis odd hw).E) :=
    (VariableSplitWitt.map_residue h .axis odd hw i).symm
  let v' := Branch.axis.target (q/2) (2-(w^q+(w^q)⁻¹)) (ρ q K (origin p q .axis w))
  have good (n : ℕ) (hn : n < q/2) : π r * π t₀^(2*n) = i (a' * v' n) := by
    dsimp only [v']
    rw [mom n hn,VariableSplitWittDisk.delta_residue,map_mul,ha',VariableSplitWitt.target,
      VariableSplitWitt.map_origin .axis odd hw,map_sub,map_ofNat,map_add,map_inv₀,map_pow]
    rfl
  obtain ⟨U,r',e,read,out⟩ := VariableOrbitShiftDivision.division A hg big
    (incl_injective q M) hs hr pos diff solves hγ hE good cv ref rep rep₀
  refine ⟨U,r',e,read,?_⟩
  rw [VariableSplitWitt.map_residue h .axis odd hw i,neg_mul] at out
  exact out

#print axioms single

end
end Proofs.Beal.VariableOrbitShiftWitt
