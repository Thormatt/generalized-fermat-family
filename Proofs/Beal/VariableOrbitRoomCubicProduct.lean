module

public import Proofs.Beal.VariableOrbitRoomCubicJet
public import Proofs.Beal.VariableOrbitRoomCubicProfile
import Mathlib.Tactic

/-! # Exact linear cancellation and the cubic residue in the four-factor product -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicProduct
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableCusp VariableOrbitRoomCubicJet VariableOrbitRoomCubicProfile
variable {R K : Type*} [CommRing R] [Field K] (π : R →+* K)

def base (l : R) := (X:R[X])^2-C (l^2)
def slope (A : R) (u : Fin 4 → R) (i : Fin 4) := C (-2*A*u i)*X
def consts (v : Fin 4 → R) (i : Fin 4) := C (v i)
def oddTerm (v : Fin 4 → R) (i : Fin 4) := C (v i)*X

theorem zero (A : R) {u : Fin 4 → R} (h : all4 u=0) : all4 (slope A u)=0 := by
  have h' := congrArg (C : R →+* R[X]) h
  simp only [all4,map_add,map_zero] at h'
  simp only [all4,slope,map_mul]
  linear_combination (C (-2)*C A*X)*h'

theorem image {S : Type*} [CommRing S] (f : R →+* S) (r : R) (a b c : Fin 4 → R) :
    f (three r a b c) = three (f r) (f ∘ a) (f ∘ b) (f ∘ c) := by
  simp only [three,all4,map_add,map_sub,map_mul,map_pow,Function.comp_apply]

theorem eval (n3 : (3:K) ≠ 0) (l A B H : K) {u : Fin 4 → K} (h : all4 u=0) :
    three (base l) (fun i => (C (-2*A)*X)*C (u i))
      (fun i => C (A^2-2*l*B)*C (u i)^2) (fun i => (C (-2*H)*X)*C (u i)^3) =
    C (all4 (fun i => u i^3))*X*(e l A B H).comp (X^2) := by
  have h' : all4 (fun i => C (u i))=0 := by
    simpa only [all4,map_add,map_zero] using congrArg (C : K →+* K[X]) h
  have nz : (3:K[X]) ≠ 0 := by simpa only [map_ofNat] using (C_ne_zero.mpr n3)
  have rel : (3:K[X])*C (8/3*A^3)=C (8*A^3) := by
    rw [← map_ofNat C 3,← map_mul]
    congr 1
    field_simp
  apply mul_left_cancel₀ nz
  rw [identity _ _ _ _ _ h']
  simp only [e,sub_comp,add_comp,mul_comp,pow_comp,X_comp,C_comp,base]
  rw [show all4 (fun i => C (u i)^3)=C (all4 (fun i => u i^3)) by
    simp only [all4,map_add,map_pow]]
  simp only [map_mul,map_neg,map_ofNat,map_pow] at rel ⊢
  linear_combination (C (all4 (fun i => u i^3))*X^3*(X^2-C l^2))*rel

theorem reduced (n3 : (3:K) ≠ 0) {l A : R} {B H : K} {u b c : Fin 4 → R}
    (h : all4 u=0)
    (rb : ∀ i, π (b i) = ((π A)^2-2*π l*B)*(π (u i))^2)
    (rc : ∀ i, π (c i) = -2*H*(π (u i))^3) :
    red π (three (base l) (slope A u) (consts b) (oddTerm c)) =
      C (all4 (fun i => π (u i)^3))*X*(e (π l) (π A) B H).comp (X^2) := by
  have h' : all4 (π ∘ u)=0 := by
    simpa only [all4,map_add,map_zero,Function.comp_apply] using congrArg π h
  rw [image]
  refine Eq.trans ?_ (eval n3 (π l) (π A) B H h')
  congr 1
  · simp only [base,map_sub,map_pow,red_C,red_X]
  · funext i
    simp only [Function.comp_apply,slope,map_mul,red_X,red_C,map_neg,map_ofNat];ring
  · funext i
    simp only [Function.comp_apply,consts,red_C,rb,map_mul,map_pow]
  · funext i
    simp only [Function.comp_apply,oddTerm,map_mul,red_X,red_C,rc,map_pow];ring

#print axioms zero
#print axioms eval
#print axioms reduced

end
end Proofs.Beal.VariableOrbitRoomCubicProduct
