module

public import Proofs.Beal.VariableOrbitRoomCubicIntegral
import Mathlib.Tactic

/-! # A conjugate pair over the original unramified disk -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicRoots
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt
open VariableAmbient hiding J
open VariableAwayAssembly (f embed f_embed)
open VariableOrbitRankInfinityReduction (Red UnitsLift)
open VariableOrbitRankInfinityDistinct (Labels J L C)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)

open VariableOrbitRankInfinityResidue (tangent)
open VariableOrbitRankProduct (δ Y)
open VariableOrbitRankCross (cross)
open VariableOrbitRankInfinityFour (Point)
variable {p q m g : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] {v : B}
    {K : Type*} [Field K] [Finite K] [CharP K q] {w : K}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
    {x j k l F : B} {x₀ j₀ k₀ l₀ F₀ : K} {a b n : ℤ}
local notation "π" => ρ q K
local notation "ι" => incl q K
local notation "φ" => RingHom.comp (f E h hw) (embed E h hv)
local notation "D₀" => ((a:B)-b)
local notation "S₀" => ((a:B)+b)
local notation "Z₀" => VariableOrbitRankProduct.Z
set_option maxHeartbeats 3300000
set_option maxRecDepth 8500
open VariableOrbitRankInfinityWitt (units)
open VariableOrbitRankInfinitySign (map_scale map_delta map_R)
open VariableOrbitRankInfinityLinear (step)


open VariableOrbitRankProduct (R)
open VariableOrbitRoomCubicPair (Pair)
variable [IsCMField B] {u : B}
local notation "θ" => IsCMField.complexConj B
local notation "Y₁" => ordinate g F (Z₀ D₀ S₀ x j) (Z₀ D₀ S₀ x l)
local notation "μ" => ((1-2*F)*((n:B)/D₀*(R x j-R x k)))
local notation "ν" => ((1-2*F₀)*((n:K)/((a:K)-b)*(R x₀ j₀-R x₀ k₀)))

theorem roots (big : 2<p) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
  (hx : Red π ι (φ x) x₀) (hj : Red π ι (φ j) j₀)
  (hk : Red π ι (φ k) k₀) (hl : Red π ι (φ l) l₀)
  (s : Labels p x₀ j₀ k₀ l₀) (cc : F=cross (δ x) (δ j) (δ k) (δ l))
  (c₀ : F₀=cross (δ x₀) (δ j₀) (δ k₀) (δ l₀)) (t : 2*F₀-1≠0)
    (z : Labels p x j k l) (nz : Z₀ D₀ S₀ x l≠0)
    (pow : u^q=Z₀ D₀ S₀ x j*Z₀ D₀ S₀ x k/(Z₀ D₀ S₀ x l)^2)
    (hg : 2*g+1=q) (large : 7≤q) (hm : 1 ≤ m) :
    ∃ D y y' r r' a' : W q K,
      ι D = φ (scale F) ∧ π D = scale F₀ ∧ ι y=φ u ∧ ι y'=φ (θ u) ∧
      ι a'=φ μ ∧ π a'=ν ∧
      Pair π ((q:W q K)^m) 1 a' ((π a')^2/2) ((π a')^3/6) y y' ∧
      π r=0 ∧ π r'=0 ∧ φ Y₁=φ (ref g F)*(1-2*ι r) ∧
      φ (θ Y₁)=φ (ref g F)*(1-2*ι r') := by
  obtain ⟨D,y,r,_,hd,rd,ey,rr,_,_,oy⟩ :=
    VariableOrbitRankInfinityCoordinates.lift (g:=g) E h hv hw big div nd hx hj hk hl s cc c₀ t z nz pow
  obtain ⟨nz',pw',_,_,_,yc⟩ := VariableOrbitRankInfinityConjugate.values z cc nz pow g
  have inv {v : B} {r : K} (a : Red π ι (φ v) r) (b : IsPrimitiveRoot r p) :
      Red π ι (φ v⁻¹) r⁻¹ := by
    rw [map_inv₀]
    exact a.inv units (b.ne_zero hp.out.ne_zero)
  have e : F=cross (δ x⁻¹) (δ j⁻¹) (δ k⁻¹) (δ l⁻¹) := by
    simpa only [VariableOrbitRankInfinitySign.delta_inv] using cc
  have e' : F₀=cross (δ x₀⁻¹) (δ j₀⁻¹) (δ k₀⁻¹) (δ l₀⁻¹) := by
    simpa only [VariableOrbitRankInfinitySign.delta_inv] using c₀
  obtain ⟨_,y',r',_,_,_,ey',rr',_,_,oy'⟩ :=
    VariableOrbitRankInfinityCoordinates.lift (g:=g) E h hv hw big div nd
      (inv hx s.xx) (inv hj s.jj) (inv hk s.kk) (inv hl s.ll)
      (VariableOrbitRankInfinityTangent.mirrored s) e e' t
      (VariableOrbitRankInfinityTangent.mirrored z) nz' pw'
  have hc : Red π ι (φ F) F₀ := by
    rw [cc,c₀]
    simp only [cross,map_div₀,map_mul,map_sub,map_delta]
    exact VariableOrbitRankInfinityLift.cr units hx hj hk hl s
  have dd : Red π ι (φ D₀) ((a:K)-b) := by
    rw [map_sub,map_intCast,map_intCast]
    exact (Red.intCast a).sub (Red.intCast b)
  have nD : D₀ ≠ 0 := (map_ne_zero φ).mp (dd.nz units nd)
  have hn : Red π ι (φ ((n:B)/D₀)) (n/((a:K)-b)) := by
    rw [map_div₀,map_intCast]
    exact (Red.intCast n).div dd units nd
  have eq : S₀=(q:B)^(m+1)*(n:B) := by exact_mod_cast div
  obtain ⟨a',ea,ra,pa⟩ := VariableOrbitRoomCubicIntegral.lift units φ
    (incl_injective q K) big large hg hm (onto q K) (kernel q K) hn hc hx hj hk hl s (v:=y) (w:=y')
    (by rw [ey,←map_pow,VariableOrbitRoomCubicRatio.formula big (by norm_num) nD eq z cc nz pow])
    (by rw [ey',←map_pow,VariableOrbitRoomCubicRatio.opposite big (by norm_num) nD eq z cc nz' pw'])
  exact ⟨D,y,y',r,r',a',hd,rd,ey,ey',ea,ra,pa,rr,rr',oy,by rw [yc,oy']⟩

#print axioms roots

end
end Proofs.Beal.VariableOrbitRoomCubicRoots
