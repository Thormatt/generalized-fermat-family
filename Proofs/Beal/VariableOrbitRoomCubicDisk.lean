module

public import Proofs.Beal.VariableOrbitRoomCubicRoots
import Mathlib.Tactic

/-! # Common reference coordinates for each conjugate pair -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicDisk
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRoomCubicPair (Pair)

def Near {O K L : Type*} [CommRing O] [Field K] [Field L]
    (π : O →+* K) (ι : O →+* L) (q m : ℕ) (D : O) (Y₀ X Y X' Y' : L) (u : O) : Prop :=
  ∃ v w s s' : O,
    X=ι (D*v) ∧ Y=Y₀*(1-2*ι s) ∧ π s=0 ∧
    X'=ι (D*w) ∧ Y'=Y₀*(1-2*ι s') ∧ π s'=0 ∧
    Pair π ((q:O)^m) 1 u ((π u)^2/2) ((π u)^3/6) v w

theorem move {O K L O' K' L' : Type*} [CommRing O] [Field K] [Field L]
    [CommRing O'] [Field K'] [Field L'] {π : O →+* K} {ι : O →+* L}
    {π' : O' →+* K'} {ι' : O' →+* L'} {q m : ℕ} {D u : O} {Y₀ X Y X' Y' : L}
    (I : O →+* O') (i : K →+* K') (φ : L →+* L')
    (ri : ∀ x, π' (I x)=i (π x)) (fi : ∀ x, ι' (I x)=φ (ι x))
    (h : Near π ι q m D Y₀ X Y X' Y' u) :
    Near π' ι' q m (I D) (φ Y₀) (φ X) (φ Y) (φ X') (φ Y') (I u) := by
  obtain ⟨v,w,s,s',rfl,rfl,z,rfl,rfl,z',B,C,D',rb,rc,rd,rfl,rfl⟩ := h
  refine ⟨I (1+(q:O)^m*u+((q:O)^m)^2*B+((q:O)^m)^3*C),
    I (1-(q:O)^m*u+((q:O)^m)^2*B+((q:O)^m)^3*D'),I s,I s',?_,?_,?_,?_,?_,?_,I B,I C,I D',?_,?_,?_,?_,?_⟩
  all_goals try rw [← map_mul I,fi]
  all_goals simp only [ri,fi,z,z',rb,rc,rd,map_zero,map_one,map_pow,map_neg,map_ofNat,map_natCast,
    map_add,map_sub,map_mul,map_div₀]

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
variable [IsCMField B] {u : B}
local notation "θ" => IsCMField.complexConj B
local notation "Y₁" => ordinate g F (Z₀ D₀ S₀ x j) (Z₀ D₀ S₀ x l)
local notation "μ" => ((1-2*F)*((n:B)/D₀*(R x j-R x k)))
local notation "ν" => ((1-2*F₀)*((n:K)/((a:K)-b)*(R x₀ j₀-R x₀ k₀)))

theorem disk (big : 2<p) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
  (hx : Red π ι (φ x) x₀) (hj : Red π ι (φ j) j₀)
  (hk : Red π ι (φ k) k₀) (hl : Red π ι (φ l) l₀)
  (s : Labels p x₀ j₀ k₀ l₀) (cc : F=cross (δ x) (δ j) (δ k) (δ l))
  (c₀ : F₀=cross (δ x₀) (δ j₀) (δ k₀) (δ l₀)) (t : 2*F₀-1≠0)
    (z : Labels p x j k l) (nz : Z₀ D₀ S₀ x l≠0)
    (pow : u^q=Z₀ D₀ S₀ x j*Z₀ D₀ S₀ x k/(Z₀ D₀ S₀ x l)^2)
    (hg : 2*g+1=q) (large : 7≤q) (hm : 1 ≤ m) {D : W q K} (hd : ι D=φ (scale F)) :
    ∃ a' : W q K, ι a'=φ μ ∧ π a'=ν ∧ Near π ι q m D (φ (ref g F))
      (φ (scale F*u)) (φ Y₁) (φ (θ (scale F*u))) (φ (θ Y₁)) a' := by
  obtain ⟨D',y,y',r,r',a',hd',_,ey,ey',ea,ra,pa,rr,rr',oy,oy'⟩ :=
    VariableOrbitRoomCubicRoots.roots E h hv hw big div nd hx hj hk hl s cc c₀ t z nz pow hg large hm
  obtain ⟨_,_,ex,_,_,_⟩ := VariableOrbitRankInfinityConjugate.values z cc nz pow g
  refine ⟨a',ea,ra,y,y',r,r',?_,oy,rr,?_,oy',rr',pa⟩
  · rw [map_mul,map_mul,hd,ey]
  · rw [ex,map_mul,map_mul,hd,ey']

#print axioms move
#print axioms disk

end
end Proofs.Beal.VariableOrbitRoomCubicDisk
