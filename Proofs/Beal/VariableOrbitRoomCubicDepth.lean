module

public import Proofs.Beal.VariableOrbitRoomCubicShape
public import Proofs.Beal.VariableOrbitRoomCubicMark
import Mathlib.Tactic

/-! # A common mark at three times the original depth -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicDepth
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableCusp VariableOrbitRoomCubicJet VariableOrbitRoomCubicProduct
open VariableOrbitRoomCubicShape VariableOrbitRoomCubicQuadratic
open VariableOrbitRoomCubicVector (b)
variable {R K : Type*} [CommRing R] [Field K] (π : R →+* K)
    {q g m : ℕ} {l A : R} {B H : K} {u t s : Fin 4 → R}

def moment (u : Fin 4 → R) := all4 (fun i => π (u i)^3)

theorem marked {G : R[X]} (hg : 2*g+1=q) (pos : 0<g) (hπ : (q:K)=0) (surj : Function.Surjective π)
    (n3 : (3:K)≠0) (hm : 1≤m) (h : all4 u=0)
    (at₀ : ∀ i, At π ((q:R)^m) l A B H (u i) (t i) (s i)) :
    Marked π q G (D g t s) (2*g+8) (3*m)
      (-mark g (fun j => moment π u*b g (π l) (π A) B H j)) := by
  let d := (q:R)^m
  have hd : π d=0 := by rw [show d=(q:R)^m from rfl,map_pow,map_natCast,hπ,zero_pow (by omega)]
  choose y z ry rz e using fun i => factor π hd (at₀ i)
  let V (i : Fin 4) := (X-C (t i))*(X+C (s i))
  have jets (i : Fin 4) :
      Jet (C d) (V i) (base l) (slope A u i) (consts y i) (oddTerm z i) :=
    ⟨0,by rw [mul_zero,add_zero];exact e i⟩
  obtain ⟨w,ew⟩ := four jets (VariableOrbitRoomCubicProduct.zero A h)
  let E := X^(2*g)*(three (base l) (slope A u) (consts y) (oddTerm z)+C d*w)
  have power : (q:R[X])^(3*m)=C d^3 := by rw [mul_comm 3,pow_mul];simp only [d,map_pow,map_natCast]
  have eq : D g t s=P g l d A u y+(q:R[X])^(3*m)*E := by
    change X^(2*g)*(V 0*V 1*V 2*V 3) = _
    rw [power,ew,P];unfold E;ring
  refine VariableOrbitRoomCubicMark.marked hg pos hπ surj (by omega)
    (shape q g l d A u y) eq ?_ ?_
  · rw [eq,power]
    simp only [P,base,map_add,map_mul,map_pow,map_sub,red_C,red_X,hd]
    simp
  · rw [show E=X^(2*g)*(three (base l) (slope A u) (consts y) (oddTerm z)+C d*w) from rfl,
      map_mul,map_pow,red_X,map_add,map_mul,red_C,hd,map_zero,zero_mul,add_zero,
      reduced π n3 h ry rz]
    rw [moment,pow_succ];ring

#print axioms marked

end
end Proofs.Beal.VariableOrbitRoomCubicDepth
