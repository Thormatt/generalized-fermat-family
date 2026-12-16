module

public import Proofs.Beal.VariableOrbitRankInfinityWitt
import Mathlib.Tactic

/-! # Integral coordinates for the paired ratio with its first digit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityCoordinates
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt
open VariableAmbient hiding J
open VariableAwayAssembly (f embed f_embed)
open VariableOrbitRankInfinityReduction (Red UnitsLift)
open VariableOrbitRankInfinityDistinct (Labels J L C)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)
open VariableOrbitRankInfinityDepth (leading displacement shift)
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
local notation "e₀" => ((q:B)^(m+1))
local notation "Λ" => leading D₀ S₀ (n:B) x j k l
local notation "ν" => tangent ((a:K)-b) n F₀ x₀ j₀ k₀
theorem reduce (big : 2<p) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
  (hx : Red π ι (φ x) x₀) (hj : Red π ι (φ j) j₀)
  (hk : Red π ι (φ k) k₀) (hl : Red π ι (φ l) l₀)
  (s : Labels p x₀ j₀ k₀ l₀) (cc : F=cross (δ x) (δ j) (δ k) (δ l))
  (c₀ : F₀=cross (δ x₀) (δ j₀) (δ k₀) (δ l₀)) (t : 2*F₀-1≠0) :
    Red π ι (φ (scale F)) (scale F₀) ∧ Red π ι (φ (displacement F e₀ Λ)) ν ∧
    Red π ι (φ (shift F e₀ Λ)) 0 := by
  have D : Red π ι (φ D₀) ((a:K)-b) := by
    rw [map_sub,map_intCast,map_intCast]
    exact (Red.intCast a).sub (Red.intCast b)
  have N : Red π ι (φ (n:B)) (n:K) := by rw [map_intCast];exact Red.intCast n
  have e : Red π ι (φ e₀) 0 := by
    rw [map_pow,map_natCast]
    have e' := (show Red π ι (q:T q K) (q:K) from Red.natCast q).pow (m+1)
    rwa [CharP.cast_eq_zero K q,zero_pow (Nat.succ_ne_zero m)] at e'
  have S : Red π ι (φ S₀) 0 := by
    have eq : S₀=e₀*(n:B) := by exact_mod_cast div
    rw [eq,map_mul]
    simpa only [zero_mul] using e.mul N
  have c : φ F = cross (δ (φ x)) (δ (φ j)) (δ (φ k)) (δ (φ l)) := by
    rw [cc]
    simp only [cross,map_div₀,map_mul,map_sub,map_delta]
  have R := VariableOrbitRankInfinityLift.lift units big D S N nd e hx hj hk hl s c c₀ t
  simpa only [displacement,shift,leading,step,Y,VariableOrbitRankProduct.Z,VariableOrbitRankProduct.r,map_R,
    map_scale,map_div₀,map_mul,map_sub,map_neg,map_add,map_pow,map_one,map_ofNat] using R

theorem lift (big : 2<p) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
  (hx : Red π ι (φ x) x₀) (hj : Red π ι (φ j) j₀)
  (hk : Red π ι (φ k) k₀) (hl : Red π ι (φ l) l₀)
  (s : Labels p x₀ j₀ k₀ l₀) (cc : F=cross (δ x) (δ j) (δ k) (δ l))
  (c₀ : F₀=cross (δ x₀) (δ j₀) (δ k₀) (δ l₀)) (t : 2*F₀-1≠0)
    (z : Labels p x j k l) {u : B}
    (nz : Z₀ D₀ S₀ x l≠0) (pow : u^q=Z₀ D₀ S₀ x j*Z₀ D₀ S₀ x k/(Z₀ D₀ S₀ x l)^2) :
    ∃ d y r c : W q K,
      ι d=φ (scale F) ∧ π d=scale F₀ ∧ ι y=φ u ∧ π r=0 ∧ π c=ν ∧
      y^q=1-d*(q:W q K)^(m+1)*c ∧
      φ (ordinate g F (Z₀ D₀ S₀ x j) (Z₀ D₀ S₀ x l))=φ (ref g F)*(1-2*ι r) := by
  obtain ⟨⟨d,hd,rd⟩,⟨c,hc,rc⟩,⟨r,hr,rr⟩⟩ :=
    reduce E h hv hw big div nd hx hj hk hl s cc c₀ t
  have ne : d≠0 := by
    obtain ⟨a',b'⟩ := VariableOrbitRankInfinityFour.good c₀ s.ja s.ka s.la s.jk s.jl s.lk
    have sd : scale F₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ t)) (mul_ne_zero a' b')
    exact fun e => sd (by rw [←rd,e,map_zero])
  have sd : scale F ≠ 0 := fun e => ne (incl_injective q K (by rw [hd,e,map_zero,map_zero]))
  have nt : 2*F-1 ≠ 0 := fun e => sd (by rw [scale,e];simp)
  have eq : S₀=e₀*(n:B) := by exact_mod_cast div
  obtain ⟨up,ord⟩ := VariableOrbitRankInfinityDepth.factor g e₀ eq
    (z.xx.ne_zero hp.out.ne_zero) (z.jj.ne_zero hp.out.ne_zero)
    (z.kk.ne_zero hp.out.ne_zero) (z.ll.ne_zero hp.out.ne_zero) z.ja z.ka z.la z.jk
    (VariableOrbitRankInfinityLift.square big z.xx) (by norm_num) cc sd nt nz pow
  have ep : (φ u)^q=ι (1-d*(q:W q K)^(m+1)*c) := by
    rw [← map_pow,up,map_sub,map_one,map_mul,map_mul,←hd,←hc,map_pow,map_natCast]
    simp only [map_sub,map_mul,map_pow,map_natCast,map_one]
  obtain ⟨y,ey,py⟩ := VariableOrbitShiftLift.integral E h hv hw u ep
  exact ⟨d,y,r,c,hd,rd,ey,rr,rc,py,by rw [ord,map_mul,map_sub,map_one,map_mul,map_ofNat,hr]⟩

#print axioms reduce
#print axioms lift

end
end Proofs.Beal.VariableOrbitRankInfinityCoordinates
