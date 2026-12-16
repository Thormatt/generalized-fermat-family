module

public import Proofs.Beal.VariableOrbitRoomCubicConstants
public import Proofs.Beal.VariableOrbitRoomCubicRepresent
public import Proofs.Beal.VariableOrbitRoomCubicRow
import Mathlib.Tactic

/-! # One reference and four pairs of representatives on the same disk -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicFour
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

open VariableCusp VariableSplitLocal
open VariableOrbitRoomCubicCenter (center)
open VariableOrbitRoomCubicQuadratic (At)

variable {R L : Type*} [CommRing R] [Field L] {π : R →+* L}
    {q g m : ℕ} {x d : R} (D : Disk q π x d)
    {k : Type*} [Field k] [CharZero k] {ι : R →+* k}
    [Fact q.Prime] [CharP L q] [Finite L]
    {K : Type*} [Field K] [Finite K] [CharP K q] {incl : K →+* L}
    [IsAdicComplete (Ideal.span {(q:R)}) R]
    {δ₀ : K} {δ : R} {A₀ B₀ : k}
    {A B A' B' : Fin 4 → k} {v w s s' u : Fin 4 → R}
    {S : R → R}

include D in
theorem four (hg : 2*g+1=q) (hι : Function.Injective ι)
    (hs : ∀ y, (S y)^2 = (radicand q x d).eval y)
    (hr : ∀ y, (q:R) ∣ S y - 1) (hm : 1 ≤ m)
    (hδ : π δ = incl δ₀) (nd : π δ≠0) (three : (3:L)≠0)
    (ref : A₀^q=B₀^2-ι d) (a₀ : A₀=ι δ) (b₀ : B₀=(ι δ)^(g+1)/2)
    (curve : ∀ e, A e ^ q = (B e)^2-ι d) (a : ∀ e, A e=ι (δ*v e))
    (b : ∀ e, B e=B₀*(1-2*ι (s e))) (zero : ∀ e, π (s e)=0)
    (curve' : ∀ e, A' e ^ q = (B' e)^2-ι d) (a' : ∀ e, A' e=ι (δ*w e))
    (b' : ∀ e, B' e=B₀*(1-2*ι (s' e))) (zero' : ∀ e, π (s' e)=0)
    (pair : ∀ e, VariableOrbitRoomCubicPair.Pair π ((q:R)^m) 1 (u e)
      ((π (u e))^2/2) ((π (u e))^3/6) (v e) (w e)) :
    ∃ (l P : R) (t t' : Fin 4 → R),
      π l=incl (center q g δ₀) ∧ π P=incl (VariableOrbitRoomCubicConstants.A q g δ₀) ∧
      (∀ e, Represents q ι (RingHom.id k) x S (t e) (some (A e,B e))) ∧
      (∀ e, Represents q ι (RingHom.id k) x S (t' e) (some (A' e,B' e))) ∧
      ∀ e, At π ((q:R)^m) l P (incl (VariableOrbitRoomCubicConstants.B q g δ₀))
        (incl (VariableOrbitRoomCubicConstants.H q g δ₀)) (u e) (t e) (t' e) := by
  have hd := D.origin_dvd ⟨g,hg.symm⟩
  obtain ⟨l,h,eq_l,red_l,ih,_⟩ := VariableOrbitRoomCubicReference.reference
    hg D.onto D.kernel hd hs hr hι nd ref a₀ b₀
  obtain ⟨rl,rA,rB,rH⟩ := VariableOrbitRoomCubicConstants.lift hδ red_l ih
  choose t t' reps reps' at₀ using fun e => VariableOrbitRoomCubicRepresent.paired
    hg D.onto D.kernel hd hs hr hι nd b₀ eq_l red_l ih three hm
    (curve e) (a e) (b e) (zero e) (curve' e) (a' e) (b' e) (zero' e) (pair e)
  refine ⟨l,_,t,t',rl,rA,reps,reps',?_⟩
  rw [←rB,←rH]
  exact at₀

#print axioms four

end
end Proofs.Beal.VariableOrbitRoomCubicFour
