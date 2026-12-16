module

public import Proofs.Beal.VariableOrbitProjectScale
public import Proofs.Beal.VariableOrbitProjectDiskExist
public import Proofs.Beal.VariableSplitSigned
import Mathlib.Tactic

/-! # Split classes and signed values at ordinary points in the interpolation disks -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectLocalPoint
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectScale (chart)
open VariableOrbitProjectDiskExist (abscissa equation residue)
open VariableOrbitProjectGeometric (on_curve simple curve)
open VariableOrbitProjectRelation (cl)
open VariableCover (Cover pointIdealClass powers PowerClasses)

variable {R K k : Type*} [CommRing R] [IsDomain R] [Field K] [Field k] [CharZero k]
    {g : ℕ} [hp : Fact (2*g+1).Prime] {ξ : R} {red : R →+* K}
    [IsAdicComplete (Ideal.span {1-ξ}) R]
    (surj : Function.Surjective red) (ker : ∀ a, red a=0 ↔ 1-ξ ∣ a)
    (hξ : IsPrimitiveRoot ξ (2*g+1)) (ι : R →+* k) (hi : Function.Injective ι)
    {b : k} (hb : 4*b^(2*g+1) = -1)
    [IsDedekindDomain (Cover (2*g+1) (1/4:k))]
local notation "J" => ClassGroup (Cover (2*g+1) (1/4:k))
local notation "π" => 1-ξ
local notation "X₀" => abscissa surj ker hξ
local notation "ch" => chart hξ ι hi hb

def P (i : Fin g) (v : R) : J :=
  cl ch (on_curve hξ ι hi (equation surj ker hξ i v))

local notation "p₀" => P surj ker hξ ι hi hb

def A (u : Fin g → R) : J := ∏ i, p₀ i (u i) / p₀ i 0

theorem two (i : Fin g) : p₀ i 0 ^ 2=1 := by
  unfold P
  generalize_proofs h
  simp only [map_zero] at *
  apply VariableOrbitProjectRelation.branch
  exact simple hξ (VariableOrbitProjectCyclotomic.one ker) ι hi (residue surj ker hξ i 0)

omit [IsDedekindDomain (Cover (2*g+1) (1/4:k))] in
include hi hb in
theorem nz (i : Fin g) (v : R) : b + b*ι π*ι (X₀ i v)≠0 := by
  have one : red π=0 := (ker _).mpr (dvd_refl _)
  have e : 1+ι π*ι (X₀ i v)≠0 := by
    intro h
    rw [←map_mul,←map_one ι,←map_add] at h
    have s := congrArg red (hi (h.trans (map_zero ι).symm))
    simp [one] at s
  rw [show b + b*ι π*ι (X₀ i v)=b*(1+ι π*ι (X₀ i v)) by ring]
  exact mul_ne_zero (left_ne_zero_of_mul (chart hξ ι hi hb).ha) e

variable [Fact (Odd (2*g+1))]
abbrev signed (g : ℕ) (k : Type*) [Field k] [CharZero k] [Fact (Odd (2*g+1))]
    [IsDedekindDomain (Cover (2*g+1) (1/4:k))] :=
  VariableSplitSigned.signedCharacter (2*g+1) (show (1/2:k)^2=1/4 by norm_num) (by norm_num)

theorem value (i : Fin g) (v : R) :
    ∃ t : kˣ, (t:k) = (ι (π^(g+1)*v)-1)/(ι (π^(g+1)*v)+1) ∧
      signed g k (p₀ i v)=QuotientGroup.mk' (powers (2*g+1) k) t := by
  obtain ⟨t,ht,ev⟩ := VariableSplitSigned.signed_point (show (1/2:k)^2=1/4 by norm_num)
    (by norm_num) _ _ ((ch).point (on_curve hξ ι hi (equation surj ker hξ i v))) (nz surj ker hξ ι hi hb i v)
  refine ⟨t,?_,ev⟩
  rw [ht,map_mul,map_pow,show ι π^(g+1)/2*ι v-1/2 =
    (ι π^(g+1)*ι v-1)/2 by ring,show ι π^(g+1)/2*ι v+1/2=(ι π^(g+1)*ι v+1)/2 by ring,
    div_div_div_cancel_right₀ (by norm_num : (2:k)≠0)]

#print axioms two
#print axioms nz
#print axioms value

end
end Proofs.Beal.VariableOrbitProjectLocalPoint
