module

public import Proofs.Beal.VariableOrbitMotionCriterion
import Mathlib.Tactic

/-! # A weight-one block from a single pair of local fields -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionPlaces
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableOrbitLastBlock (Blocked)
open VariableWitt VariableAmbient

variable {q : ℕ} [Fact q.Prime]
    {k : Type*} {E : Type} [Field k] [Field E] [NumberField E] [Algebra k E]
    {K F : Type*} [Field K] [CharZero K] [Field F]
    {β ζ : E} {c : PowerClasses q E}
    (j : E →+* E) (v : Eˣ)

local notation "B" => T q (ZMod q)
variable {M : Type*} [Field M] [Finite M] [CharP M q]
local notation "W" => T q M

theorem moving (Φ : K →+* K) (ι : F →+* K) (g : E →+* F) (f : E →+* K)
    (i : k →+* K) (b : K) (t a : PowerClasses q K)
    (fixed : ∀ y, Φ (ι y)=ι y) (desc : ∀ y, Φ y=y → ∃ z, ι z=y)
    (hz : IsPrimitiveRoot ζ q) (sign : powerMap q j c=c⁻¹)
    (fix : j.comp (algebraMap k E)=algebraMap k E) (neg : j β= -β)
    (hv : (v:E)=((2*β)⁻¹)^2)
    (base : f.comp (algebraMap k E)=i)
    (kill : powerMap q f c=1) (sq : ∀ u, f u=ι (g u))
    (nb : b≠0) (ht : powerMap q Φ t=t) (ha : powerMap q Φ a=a)
    (moves : powerMap q g c≠1) (visible : powerMap q f (powerClass q v)≠1) :
    Blocked (K:=fun _ : Unit => K) q β (fun _ => i) (fun _ => b)
      (fun _ => t) (fun _ => a) c := by
  have live : c≠1 := by rintro rfl; exact moves (map_one _)
  exact VariableOrbitMotionCriterion.blocked Φ ι (fun _ : Unit => g) j v (fun _ => f)
    (fun _ => b) (fun _ => t) (fun _ => a) hz live sign fix neg hv (fun _ => base)
    (fun _ => kill) fixed desc (fun _ => sq) (fun _ => nb) () ht (Or.inl ⟨moves,visible,ha⟩)

local notation "φ" => VariableOrbitWittInclude.ext q (frobenius M q)
variable (u : ZMod q →+* M)
local notation "inc" => VariableOrbitWittInclude.ext q u

theorem witt (g : E →+* B) (f : E →+* W) (i : k →+* W) (b : W)
    (t a : PowerClasses q W)
    (hz : IsPrimitiveRoot ζ q) (sign : powerMap q j c=c⁻¹)
    (fix : j.comp (algebraMap k E)=algebraMap k E) (neg : j β= -β)
    (hv : (v:E)=((2*β)⁻¹)^2)
    (base : f.comp (algebraMap k E)=i)
    (kill : powerMap q f c=1) (sq : ∀ y, f y=inc (g y))
    (nb : b≠0) (ht : powerMap q φ t=t) (ha : powerMap q φ a=a)
    (moves : powerMap q g c≠1) (visible : powerMap q f (powerClass q v)≠1) :
    Blocked (K:=fun _ : Unit => W) q β (fun _ => i) (fun _ => b)
      (fun _ => t) (fun _ => a) c :=
  moving j v φ inc g f i b t a (VariableOrbitWittGal.fixed q u)
    (VariableOrbitWittGal.descend q u) hz sign fix neg hv base kill sq nb ht ha moves visible

#print axioms moving
#print axioms witt

end
end Proofs.Beal.VariableOrbitMotionPlaces
