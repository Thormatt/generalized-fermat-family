module

public import Proofs.Beal.VariableOrbitMotionOffset
import Mathlib.Tactic

/-! # A stationary local class cannot realize a moving translation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionEndpoint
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

omit [Fact q.Prime] [NumberField E] [CharZero K] in
theorem killed (ι : F →+* K) {g : E →+* F} {f : E →+* K}
    (sq : ∀ u, f u=ι (g u)) (still : powerMap q g c=1) : powerMap q f c=1 := by
  have eq : powerMap q f c=powerMap q ι (powerMap q g c) := by
    obtain ⟨w,rfl⟩ := VariableOrbitInflation.onto c
    exact congrArg (powerClass q) (Units.ext (sq (w:E)))
  rw [eq,still,map_one]

theorem stationary (Φ : K →+* K) (ι : F →+* K) (g : E →+* F) (f : E →+* K)
    (i : k →+* K) (b : K) (t a : PowerClasses q K)
    (fixed : ∀ y, Φ (ι y)=ι y) (desc : ∀ y, Φ y=y → ∃ z, ι z=y)
    (hz : IsPrimitiveRoot ζ q) (sign : powerMap q j c=c⁻¹)
    (fix : j.comp (algebraMap k E)=algebraMap k E) (neg : j β= -β)
    (hv : (v:E)=((2*β)⁻¹)^2)
    (base : f.comp (algebraMap k E)=i)
    (sq : ∀ u, f u=ι (g u))
    (nb : b≠0) (ht : powerMap q Φ t=t)
    (live : c≠1) (still : powerMap q g c=1) (moves : powerMap q Φ a≠a) :
    Blocked (K:=fun _ : Unit => K) q β (fun _ => i) (fun _ => b)
      (fun _ => t) (fun _ => a) c :=
  VariableOrbitMotionCriterion.blocked Φ ι (fun _ : Unit => g) j v (fun _ => f)
    (fun _ => b) (fun _ => t) (fun _ => a) hz live sign fix neg hv (fun _ => base)
    (fun _ => killed ι sq still) fixed desc (fun _ => sq) (fun _ => nb) () ht (Or.inr ⟨still,moves⟩)

#print axioms stationary

end
end Proofs.Beal.VariableOrbitMotionEndpoint
