module

public import Proofs.Beal.VariableOrbitRoomCubicCenter
public import Proofs.Beal.VariableOrbitRoomCubicCusp
public import Proofs.Beal.VariableOrbitRoomCubicVector
public import Proofs.Beal.VariableSplitSamples
import Mathlib.Tactic

/-! # Normalized cubic coefficients over the small residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicConstants
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 6500

open VariableOrbitRoomCubicCenter (center map_center center_pow)
open VariableOrbitRoomCubicCusp (first middle last)
open VariableOrbitRoomCubicVector (b)
open VariableSplitSamples (transport)

variable {K : Type*} [Field K] [Finite K]
    (q g : ℕ) [Fact q.Prime] [CharP K q]

def J (δ : K) := δ * center q g δ ^ 2

def A (δ : K) := first (8:K)⁻¹ (center q g δ) (J q g δ)
def B (δ : K) := middle (8:K)⁻¹ (center q g δ) (J q g δ)
def H (δ : K) := last (center q g δ) (J q g δ)

/-- The profile depends only on the cusp data and the reference abscissa. -/
def profile (γ δ : K) : ℕ → K :=
  transport γ (b g (center q g δ) (A q g δ) (B q g δ) (H q g δ))

variable {q g}

theorem J_pow (hg : 2*g+1=q) {δ : K} (nd : δ≠0) : J q g δ ^ q = 4/δ := by
  rw [J,mul_pow,pow_right_comm _ 2 q,center_pow,div_pow,←pow_mul,
    show (g+1)*2=q+1 by omega,pow_succ δ q]
  field_simp
  ring

variable {R L : Type*} [CommRing R] [Field L] [Finite L] [CharP L q]
    {π : R →+* L} {incl : K →+* L} {δ l h : R} {δ₀ : K}

theorem lift (hδ : π δ = incl δ₀) (rl : π l = center q g (π δ)) (ih : 8*h=1) :
    π l = incl (center q g δ₀) ∧
    π (first h l (δ*l^2)) = incl (A q g δ₀) ∧
    middle (π h) (π l) (π (δ*l^2)) = incl (B q g δ₀) ∧
    last (π l) (π (δ*l^2)) = incl (H q g δ₀) := by
  have el : π l = incl (center q g δ₀) := by rw [rl,hδ,map_center]
  have eJ : π (δ*l^2) = incl (J q g δ₀) := by rw [map_mul,map_pow,hδ,el,J,map_mul,map_pow]
  have eh : π h = (8:L)⁻¹ := eq_inv_of_mul_eq_one_right
    (by rw [←map_ofNat π 8,←map_mul,ih,map_one])
  refine ⟨el,?_,?_,?_⟩
  · rw [first,map_mul,map_mul,map_mul,map_neg,map_ofNat,eh,el,eJ,A,first,
      map_mul,map_mul,map_mul,map_neg,map_ofNat,map_inv₀,map_ofNat]
  · rw [eh,el,eJ,B]
    simp only [middle,map_mul,map_sub,map_pow,map_inv₀,map_ofNat]
  · rw [el,eJ,H]
    simp only [last,map_mul,map_add,map_sub,map_pow,map_div₀,map_neg,map_ofNat]

#print axioms J_pow
#print axioms lift

end
end Proofs.Beal.VariableOrbitRoomCubicConstants
