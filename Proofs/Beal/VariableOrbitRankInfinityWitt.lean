module

public import Proofs.Beal.VariableOrbitRankInfinityLift
public import Proofs.Beal.VariableOrbitRankInfinitySign
public import Proofs.Beal.VariableOrbitRankInfinityPlaces
public import Proofs.Beal.VariableOrbitShiftChart
import Mathlib.Tactic

/-! # The four labels at a Witt place and the common scale -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityWitt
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

theorem units : UnitsLift π := VariableOrbitRankInfinityReduction.units (onto q K) (kernel q K)

theorem root : Red π ι (φ v) (w^q) := by
  refine ⟨(liftRoot q w)^q,?_,?_⟩
  · rw [map_pow]
    change (VariableAmbient.Z q w)^q = f E h hw (embed E h hv v)
    rw [f_embed]
  rw [map_pow,residue_liftRoot]

theorem labels (o : Bool) :
    Red π ι (φ v) (w^q) ∧ Red π ι (φ (J o v)) (J o (w^q)) ∧
    Red π ι (φ (v^4)) ((w^q)^4) ∧ Red π ι (φ (L o v)) (L o (w^q)) := by
  have pow (n : ℕ) : Red π ι (φ (v^n)) ((w^q)^n) := by
    rw [map_pow];exact (root E h hv hw).pow _
  exact ⟨root E h hv hw,by cases o;exact pow 3;exact pow 12,pow 4,
    by cases o;exact pow 12;exact pow 3⟩

omit [Finite K] [CharP K q] in
include h hw in
theorem primitive : IsPrimitiveRoot (w^q) p :=
  hw.pow_of_coprime q ((Nat.coprime_primes hq.out hp.out).mpr h.ne)

theorem ratio (big : 32<p) (o : Bool) : Red π ι (φ (C o v)) (C o (w^q)) := by
  obtain ⟨x,j,k,l⟩ := labels E h hv hw o
  have t := VariableOrbitRankInfinityDistinct.labels (primitive h hw) big o
  have r := VariableOrbitRankInfinityLift.cr (units (q:=q) (K:=K)) x j k l t
  rw [VariableOrbitRankInfinitySign.map_C]
  cases o <;> simpa only [C,J,L,ite_false,Bool.false_eq_true,ite_true,map_pow] using r

theorem scaled (big : 32<p) (o : Bool) : Red π ι (φ (scale (C o v))) (scale (C o (w^q))) := by
  have t := VariableOrbitRankInfinityDistinct.labels (primitive h hw) big o
  obtain ⟨a,b⟩ := VariableOrbitRankInfinityFour.good rfl t.ja t.ka t.la t.jk t.jl t.lk
  rw [VariableOrbitRankInfinitySign.map_scale]
  exact VariableOrbitRankInfinityResidue.scale_red units (ratio E h hv hw big o) a b

#print axioms root
#print axioms ratio
#print axioms scaled

end
end Proofs.Beal.VariableOrbitRankInfinityWitt
