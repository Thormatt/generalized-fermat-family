module

public import Proofs.Beal.VariableOrbitMotionPhase
import Mathlib.Tactic

/-! # A base-place test for the exceptional weight -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionSelection
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableOrbitLastBlock (Blocked)
open VariableOrbitLastPreimage (active offset)

variable {q : ℕ} {k : Type*} {E : Type} [Field k] [Field E] [Algebra k E]
    {K : Type*} [Field K] {β ζ : E} {c : PowerClasses q E}
    (j : E →+* E) (v : Eˣ) (f : E →+* K) (i : k →+* K)
    (b : K) (t a : PowerClasses q K) (g l m : ℕ) (last : Bool)

def Mismatch (q : ℕ) (v : Eˣ) (f : E →+* K) (c : PowerClasses q E)
    (t a : PowerClasses q K) (last : Bool) : Prop :=
  ∃ (F : Type) (_ : Field F) (Φ : K →+* K) (ι : F →+* K) (u : E →+* F),
    (∀ y, Φ (ι y)=ι y) ∧ (∀ y, Φ y=y → ∃ z, ι z=y) ∧
    (∀ y, f y=ι (u y)) ∧ powerMap q Φ t=t ∧
    ((powerMap q u c≠1 ∧ powerMap q f c=1 ∧ powerMap q f (powerClass q v)≠1 ∧
       (last=true → powerMap q Φ a=a)) ∨
     (powerMap q u c=1 ∧ last=true ∧ powerMap q Φ a≠a))

variable [NumberField E] [CharZero K] [Fact q.Prime]

theorem blocked
    (hz : IsPrimitiveRoot ζ q) (sign : powerMap q j c=c⁻¹)
    (fix : j.comp (algebraMap k E)=algebraMap k E) (neg : j β= -β)
    (hv : (v:E)=((2*β)⁻¹)^2)
    (base : f.comp (algebraMap k E)=i) (nb : b≠0)
    (live : c≠1) (bad : Mismatch q v f c t a last) :
    Blocked (K:=fun _ : Unit => K) q β (fun _ => i) (fun _ => b)
      (fun _ => active q g l last t) (fun _ => offset m last a) c := by
  obtain ⟨F,fld,Φ,ι,u,fixed,desc,sq,ht,bad⟩ := bad
  have act := VariableOrbitMotionPhase.direction (G:=PowerClasses q K) (powerMap q Φ) q g l last ht
  have eq := VariableOrbitMotionPhase.test (G:=PowerClasses q K) (powerMap q Φ) m last (a:=a)
  rcases bad with ⟨nz,kill,vis,fixA⟩ | ⟨still,final,moveA⟩
  · exact VariableOrbitMotionPlaces.moving j v Φ ι u f i b _ _ fixed desc hz sign fix neg hv
      base kill sq nb act (eq.mpr fixA) nz vis
  · exact VariableOrbitMotionEndpoint.stationary j v Φ ι u f i b _ _ fixed desc hz sign fix neg hv
      base sq nb act live still (fun e => moveA (eq.mp e final))

#print axioms blocked

end
end Proofs.Beal.VariableOrbitMotionSelection
