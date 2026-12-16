module

public import Proofs.Beal.VariableOrbitTwinLift
public import Proofs.Beal.VariableOrbitRankInfinityCoordinates
import Mathlib.Tactic

/-! # Integral lifts of the matched reference and moving point -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinCoordinates
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt
open VariableAmbient hiding J
open VariableAwayAssembly (f embed f_embed)
open VariableOrbitRankInfinityReduction (Red UnitsLift)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)
open VariableOrbitRankInfinityDepth (displacement shift)
open VariableOrbitRankInfinityWitt (units)
open VariableOrbitRankProduct (Y)
open VariableOrbitTwinPoles
open VariableOrbitTwinModel (lead tangent)
variable {p q m g : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] {v : B}
    {K : Type*} [Field K] [Finite K] [CharP K q] {w : K}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
    {z : B} {z₀ : K} (o : Bool) {a b n : ℤ}
local notation "π" => ρ q K
local notation "ι" => incl q K
local notation "φ" => RingHom.comp (f E h hw) (embed E h hv)
local notation "D₀" => ((a:B)-b)
local notation "S₀" => ((a:B)+b)
local notation "F" => C z
local notation "F₀" => C z₀
local notation "e₀" => ((q:B)^(m+1))
local notation "Λ" => lead D₀ S₀ (n:B) o z
local notation "ν" => tangent ((a:K)-b) n o z₀
local notation "Y₁" => ordinate g F (Y D₀ S₀ (j o z)) (Y D₀ S₀ (l o z))
set_option maxHeartbeats 3300000
set_option maxRecDepth 8500

theorem reduce (big : 7 ≤ p) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
    (hz : Red π ι (φ z) z₀) (s : IsPrimitiveRoot z₀ p) :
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
  have R := VariableOrbitTwinLift.lift units o big D S N nd e hz s
  simpa only [displacement,shift,lead,VariableOrbitRankInfinityLinear.step,map_V,map_l,map_Y,
    VariableOrbitRankInfinitySign.map_scale,VariableOrbitTwinCross.map_C,map_div₀,map_mul,
    map_sub,map_neg,map_add,map_pow,map_one,map_ofNat] using R

theorem lift (big : 7 ≤ p) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
    (hz : Red π ι (φ z) z₀) (s : IsPrimitiveRoot z₀ p)
    (hz' : IsPrimitiveRoot z p) {u : B} (nz : Y D₀ S₀ (l o z)≠0)
    (pow : u^q=Y D₀ S₀ (j o z)*Y D₀ S₀ (k o z)/(Y D₀ S₀ (l o z))^2) :
    ∃ d y r c : W q K,
      ι d=φ (scale F) ∧ π d=scale F₀ ∧ ι y=φ u ∧ π r=0 ∧ π c=ν ∧
      y^q=1-d*(q:W q K)^(m+1)*c ∧ φ Y₁=φ (ref g F)*(1-2*ι r) := by
  obtain ⟨⟨d,hd,rd⟩,⟨c,hc,rc⟩,⟨r,hr,rr⟩⟩ :=
    reduce E h hv hw o big div nd hz s
  have eq : S₀=e₀*(n:B) := by exact_mod_cast div
  obtain ⟨up,ord⟩ := VariableOrbitTwinModel.factor hz' big o g eq nz pow
  have ep : (φ u)^q=ι (1-d*(q:W q K)^(m+1)*c) := by
    rw [← map_pow,up,map_sub,map_one,map_mul,map_mul,←hd,←hc,map_pow,map_natCast]
    simp only [map_sub,map_mul,map_pow,map_natCast,map_one]
  obtain ⟨y,ey,py⟩ := VariableOrbitShiftLift.integral E h hv hw u ep
  exact ⟨d,y,r,c,hd,rd,ey,rr,rc,py,by rw [ord,map_mul,map_sub,map_one,map_mul,map_ofNat,hr]⟩

#print axioms reduce
#print axioms lift

end
end Proofs.Beal.VariableOrbitTwinCoordinates
