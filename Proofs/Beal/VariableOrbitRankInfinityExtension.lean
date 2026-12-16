module

public import Proofs.Beal.VariableOrbitRankInfinityBranch
import Mathlib.Tactic

/-! # Moving a small disk and a displaced pair to a solvable residue extension -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityExtension
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableWitt VariableAmbient VariableSplitLocal VariableCover
open VariableOrbitRankInfinityReduction (Red UnitsLift)
open VariableOrbitRankInfinityPoint (scale beta)
open VariableOrbitWittInclude (ext integer)
variable {q : ℕ} [hq : Fact q.Prime]
    {K M : Type*} [Field K] [Finite K] [CharP K q] [Field M] [Finite M] [CharP M q]
local notation "π" => ρ q K
local notation "ι" => incl q K
local notation "π'" => ρ q M
local notation "ι'" => incl q M

set_option maxHeartbeats 2400000

open VariableOrbitRankInfinityBranch (extend)
open VariableCharacter (shift)
open VariableOrbitRankDigit (digit push)
open VariableOrbitRankPoint (profile)
open VariableSplitSamples (Solves)
open VariableCusp (Reads)
open Finset
variable [ho : Fact (Odd q)] [Algebra (ZMod q) K] (i : K →+* M)
    {x d : W q K} (A : Disk q (ρ q K) x d)
    {g m : ℕ} {u s c D : W q K} {z dbar : K}
    {X Y X₀ Y₀ β d₀ : T q M} [IsDedekindDomain (Cover q d₀)]
local notation "I" => WittVector.map i
local notation "σ" => shift q (π A.E)
local notation "R" => profile g (π A.γ) dbar
local notation "J₀" => ClassGroup (Cover q d₀)
set_option synthInstance.maxHeartbeats 220000

omit ho [Algebra (ZMod q) K] in
theorem first (hg : 2*g+1=q) (hD : π D=dbar) (nd : dbar≠0)
    (ref : (ι D)^q=((ι D)^(g+1)/2)^2-ι d) : R 0≠0 :=
  VariableOrbitRankPoint.first A hg (incl_injective q K) (incl:=RingHom.id K) rfl
    hD (by rw [hD];exact nd) ref rfl rfl

theorem move (hg : 2*g+1=q) (pos : 0<g) (hm : 1 ≤ m) (solves : Solves q i)
    (hb : β^2=d₀) (ne : β≠0) (eβ : ι' (I A.β)=β)
    (hD : π D=dbar) (nd : dbar≠0) (hc : π c=z)
    (depth : u^q=1-D*(q:W q K)^(m+1)*c) (zero : π s=0)
    (curve : X^q=Y^2-d₀) (ref : X₀^q=Y₀^2-d₀)
    (ax : X=ι' (I (D*u))) (a₀ : X₀=ι' (I D)) (b₀ : Y₀=X₀^(g+1)/2)
    (by' : Y=Y₀*(1-2*ι' (I s))) :
    ∃ (U : J₀) (y : M),
      pointIdealClass X Y curve / pointIdealClass X₀ Y₀ ref = U^(q^m:ℕ) ∧
      Reads q π' ι' (VariableSplitSigned.signedCharacter q hb ne U) y ∧
      push q (i σ) y = 2 * i (digit q σ (R 0) (∑ j ∈ range g, R j) z) := by
  have e : ι' (I d)=d₀ := by rw [←hb,←eβ,←map_pow,←map_pow,←A.square]
  cases e
  cases eβ
  have hδ : π' (I D)=i dbar := congrArg i hD
  have hv : π' (I c)=i z := congrArg i hc
  have hz : π' (I s)=0 := (congrArg i zero).trans (map_zero _)
  have hu : (I u)^q=1-I D*(q:W q M)^(m+1)*I c := by
    rw [←map_pow,depth,map_sub,map_one,map_mul,map_mul,map_pow,map_natCast]
  exact VariableOrbitRankPoint.point (extend i A) hg pos (incl_injective q M)
    hm solves (γ:=π A.γ) (E:=π A.E) rfl rfl hδ (by rw [hδ];exact (map_ne_zero i).mpr nd)
    hv hu hz curve ref (by rw [ax,map_mul]) a₀ (by rw [b₀,a₀]) by'

#print axioms first
#print axioms move

end
end Proofs.Beal.VariableOrbitRankInfinityExtension
