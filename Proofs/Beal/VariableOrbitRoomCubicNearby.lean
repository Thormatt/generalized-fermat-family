module

public import Proofs.Beal.VariableOrbitRoomCubicReference
import Mathlib.Tactic

/-! # A nearby parameter relative to the prescribed reference -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicNearby
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 6400

open VariableCusp
open VariableOrbitRoomCubicCenter (center center_pow center_ne)
variable {R K L : Type*} [CommRing R] [Field K] [Finite K] [Field L] [CharZero L]
    {q g : ℕ} [Fact q.Prime] [CharP K q]
    [IsAdicComplete (Ideal.span {(q:R)}) R]
    {π : R →+* K} {ι : R →+* L} {x d δ : R} {S : R → R}
    (hg : 2*g+1=q) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1)
    (inj : Function.Injective ι) (nd : π δ≠0)
include hg surj ker hd hs hr inj nd
variable {B₀ : L} {l : R} (b₀ : B₀=(ι δ)^(g+1)/2)
    (eq_l : (δ-x)*l^2=1) (red_l : π l=center q g (π δ))
include b₀ eq_l red_l

theorem point {A B : L} {v s : R} (curve : A^q=B^2-ι d)
    (a : A=ι (δ*v)) (b : B=B₀*(1-2*ι s)) (zero : π s=0) :
    ∃ t : R, Represents q ι (RingHom.id L) x S t (some (A,B)) ∧
      π t=π l ∧ t^2*(1+(δ*l^2)*(v-1))=l^2 := by
  obtain ⟨t,rep,eq,rt⟩ := VariableOrbitRoomCubicReference.normalized
    hg surj ker hd hs hr inj nd curve a (by rw [b,b₀]) zero
  refine ⟨t,rep,rt.trans red_l.symm,?_⟩
  linear_combination l^2*eq-t^2*eq_l

#print axioms point

end
end Proofs.Beal.VariableOrbitRoomCubicNearby
