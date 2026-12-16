module

public import Proofs.Beal.VariableOrbitRoomCubicPair
public import Proofs.Beal.VariableOrbitRankInfinityReduction
import Mathlib.Tactic

/-! # A normalized fraction at opposite arguments in an unramified ring -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicFraction
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankInfinityReduction (UnitsLift)
open VariableOrbitRoomCubicPair (Pair)

def frac {L : Type*} [Field L] (C e G U H J : L) :=
  let y := e*G*((1+e*U)/((1+e*H)*(1+e*J)))
  1+(1-2*C)*y-C*(1-C)*y^2

def quad {R : Type*} [CommRing R] (C G U H J : R) :=
  (1-2*C)*G*(U-H-J)-C*(1-C)*G^2

variable {R K L : Type*} [CommRing R] [Field K] [Field L] (π : R →+* K) (ι : R →+* L)
    (ok : UnitsLift π) {e : R}
include ok

theorem expansion (he : π e=0) (C G U H J : R) :
    ∃ y : R, frac (ι C) (ι e) (ι G) (ι U) (ι H) (ι J) =
      ι (1+e*((1-2*C)*G+e*quad C G U H J+e^2*y)) := by
  let W := (1+e*H)*(1+e*J)
  let t := U-H-J
  have is : IsUnit W := ok W (by simp [W,he])
  obtain ⟨z,hz⟩ := (show W ∣ -(H*J+(H+J+e*H*J)*t) from is.dvd)
  have form : 1+e*U=(1+e*t+e^2*z)*W := by
    unfold W at hz ⊢
    unfold t at hz ⊢
    linear_combination e^2*hz
  have quot : (1+ι e*ι U)/((1+ι e*ι H)*(1+ι e*ι J))=ι (1+e*t+e^2*z) := by
    have n := (is.map ι).ne_zero
    simp only [W,map_mul,map_add,map_one] at n
    apply (div_eq_iff n).mpr
    simpa only [W,map_mul,map_add,map_one,map_pow] using congrArg ι form
  refine ⟨(1-2*C)*G*z-C*(1-C)*G^2*(t+e*z)*(2+e*(t+e*z)),?_⟩
  simp only [frac,quot,t,quad,map_add,map_mul,map_sub,map_pow,map_one,map_ofNat]
  ring

variable {q m g : ℕ} [hq : Fact q.Prime] [CharP K q] [IsDomain R] [CharZero R]
    [IsAdicComplete (Ideal.span {(q:R)}) R] {C G U H J v w : R}
local notation "d" => ((q:R)^m)
local notation "T" => (ι ((q:R)*d))

theorem paired (inj : Function.Injective ι) (large : 7≤q) (hg : 2*g+1=q)
    (hm : 1 ≤ m) (surj : Function.Surjective π) (ker : ∀ r, π r=0 ↔ (q:R)∣r)
    (hv : ι v^q=frac (ι C) T (ι G) (ι U) (ι H) (ι J))
    (hw : ι w^q=frac (ι C) T (-ι G) (-ι U) (-ι H) (-ι J)) :
    Pair π d 1 ((1-2*C)*G) ((π ((1-2*C)*G))^2/2) ((π ((1-2*C)*G))^3/6) v w := by
  have he : π ((q:R)*d)=0 := by rw [map_mul,map_natCast,CharP.cast_eq_zero K q,zero_mul]
  obtain ⟨a,ea⟩ := expansion π ι ok he C G U H J
  obtain ⟨b,eb⟩ := expansion π ι ok he C (-G) (-U) (-H) (-J)
  simp only [map_neg,show quad C (-G) (-U) (-H) (-J)=quad C G U H J by unfold quad;ring,
    mul_neg] at eb
  refine VariableOrbitRoomCubicPair.paired π large hg hm surj ker
    (b:=quad C G U H J) (c:=a) (c':=b) (inj ?_) (inj ?_)
  · rw [map_pow,hv,ea,mul_pow]
  · rw [map_pow,hw,eb,mul_pow]

#print axioms expansion
#print axioms paired

end
end Proofs.Beal.VariableOrbitRoomCubicFraction
