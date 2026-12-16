module

public import Proofs.Beal.VariableOrbitRoomCubicNearby
public import Proofs.Beal.VariableOrbitRoomCubicQuadratic
import Mathlib.Tactic

/-! # Cubic expansion of the parameters representing both points -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicRepresent
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

open VariableOrbitRoomCubicQuadratic (At)
open VariableOrbitRoomCubicNearby (point)
open VariableOrbitRoomCubicCusp (first middle last)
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

theorem paired {h v w u s s' : R} {m : ℕ} {A B A' B' : L}
    (ih : 8*h=1) (three : (3:K)≠0) (pos : 0<m)
    (curve : A^q=B^2-ι d) (a : A=ι (δ*v)) (b : B=B₀*(1-2*ι s)) (zero : π s=0)
    (curve' : A'^q=B'^2-ι d) (a' : A'=ι (δ*w)) (b' : B'=B₀*(1-2*ι s')) (zero' : π s'=0)
    (pair : VariableOrbitRoomCubicPair.Pair π ((q:R)^m) 1 u ((π u)^2/2) ((π u)^3/6) v w) :
    ∃ t t' : R, Represents q ι (RingHom.id L) x S t (some (A,B)) ∧
      Represents q ι (RingHom.id L) x S t' (some (A',B')) ∧
      At π ((q:R)^m) l (first h l (δ*l^2)) (middle (π h) (π l) (π (δ*l^2)))
        (last (π l) (π (δ*l^2))) u t t' := by
  obtain ⟨t,rep,rt,eq⟩ := point hg surj ker hd hs hr inj nd b₀ eq_l red_l curve a b zero
  obtain ⟨t',rep',rt',eq'⟩ := point hg surj ker hd hs hr inj nd b₀ eq_l red_l curve' a' b' zero'
  have unit : ∀ r : R, π r ≠ 0 → IsUnit r := fun _ => unit_of_residue surj ker
  have vanish : π ((q:R)^m)=0 := by
    rw [map_pow,map_natCast,CharP.cast_eq_zero K q,zero_pow pos.ne']
  have nz : π l≠0 := red_l ▸ center_ne hg nd
  exact ⟨t,t',rep,rep',VariableOrbitRoomCubicCusp.paired π unit (residue_two_ne hg) three
    vanish nz rt rt' eq eq' ih pair⟩

#print axioms paired

end
end Proofs.Beal.VariableOrbitRoomCubicRepresent
