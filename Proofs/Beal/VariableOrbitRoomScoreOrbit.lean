module

public import Proofs.Beal.VariableOrbitRoomScoreFourth
import Mathlib.Tactic

/-! # Frobenius preserves every scalar congruence in the splitting ring -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomScoreOrbit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableWitt
open VariableOrbitRoomSplitProduct (eig)
open VariableOrbitRoomScore (score)

variable {N q : ℕ} [NeZero N] [Fact q.Prime] {K : Type*} [Field K] [CharP K q] [Finite K]
local notation "D" => DirichletCharacter (W q K) N

def conjugate (χ : D) : D := χ.ringHomComp (WittVector.map (frobenius K q))

omit [Finite K] in
theorem value (t : (ZMod N)ˣ → ℤ) (χ : D) :
    eig t (conjugate χ) = WittVector.map (frobenius K q) (eig t χ) := by
  simp only [conjugate,eig,map_sum,map_mul,map_intCast,MulChar.ringHomComp_apply]

omit [NeZero N] [Finite K] in
theorem power (χ : D) (a : ZMod N) :
    ρ q K (conjugate χ a) = ρ q K (χ a)^q := by rfl

theorem stable (t : (ZMod N)ˣ → ℤ) (χ : D) (j : ℕ) :
    (q:W q K)^j ∣ eig t (conjugate χ) ↔ (q:W q K)^j ∣ eig t χ := by
  rw [value]
  constructor
  · intro h
    let I : K →+* K := (frobeniusEquiv K q).symm.toRingHom
    have inv : ∀ x : W q K, WittVector.map I (WittVector.map (frobenius K q) x)=x := by
      intro x
      ext i
      rw [WittVector.map_coeff,WittVector.map_coeff]
      exact (frobeniusEquiv K q).symm_apply_apply _
    have d := map_dvd (WittVector.map I) h
    rwa [map_pow,map_natCast,inv] at d
  · intro h
    simpa only [map_pow,map_natCast] using map_dvd (WittVector.map (frobenius K q)) h

theorem invariant (t : (ZMod N)ˣ → ℤ) (χ : D) (r : ℕ) :
    score r (q:W q K) (eig t (conjugate χ)) = score r (q:W q K) (eig t χ) := by
  classical
  simp only [score,VariableOrbitRoomScore.hits,stable]

#print axioms value
#print axioms power
#print axioms stable
#print axioms invariant

end
end Proofs.Beal.VariableOrbitRoomScoreOrbit
