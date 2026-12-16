module

public import Proofs.Beal.VariableOrbitProjectTwistChart
public import Proofs.Beal.VariableOrbitProjectDiskExist
public import Proofs.Beal.VariableSplitSigned
import Mathlib.Tactic

/-! # Signed point classes on the scaled split curve -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectTwistPoint
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectDiskExist (abscissa equation residue)
variable {R K k : Type*} [CommRing R] [IsDomain R] [Field K] [Field k]
    {g : ℕ} [hp : Fact (2*g+1).Prime] {ξ : R} {red : R →+* K}
    [IsAdicComplete (Ideal.span {1-ξ}) R]
    (surj : Function.Surjective red) (ker : ∀ a, red a=0 ↔ 1-ξ ∣ a)
    (hξ : IsPrimitiveRoot ξ (2*g+1)) (ι : R →+* k) (hi : Function.Injective ι)
    {β d : k} (hβ : β^2=d) (ne : β≠0) {b : k} (hb : b^(2*g+1) = -d)
    [IsDedekindDomain (VariableCover.Cover (2*g+1) d)]
local notation "π" => 1-ξ
local notation "X₀" => abscissa surj ker hξ
open VariableCover (Cover pointIdealClass powers)
open VariableOrbitProjectGeometric (on_curve simple)
open VariableOrbitProjectRelation (cl)
open VariableOrbitProjectTwistChart (chart)
local notation "J" => ClassGroup (Cover (2*g+1) d)
local notation "ch" => chart hξ ι hi hβ ne hb

def P (i : Fin g) (t : R) : J :=
  cl ch (on_curve hξ ι hi (equation surj ker hξ i t))

local notation "p₀" => P surj ker hξ ι hi hβ ne hb

def A (u : Fin g → R) : J := ∏ i, p₀ i (u i) / p₀ i 0

theorem two (i : Fin g) : p₀ i 0 ^ 2=1 := by
  unfold P
  generalize_proofs h
  simp only [map_zero] at *
  apply VariableOrbitProjectRelation.branch
  exact simple hξ (VariableOrbitProjectCyclotomic.one ker) ι hi (residue surj ker hξ i 0)

variable [CharZero k] [Fact (Odd (2*g+1))]
local notation "χ" => VariableSplitSigned.signedCharacter (2*g+1) hβ ne

/-- The branch scale cancels before the evaluation is reduced to a
power class. The first coordinate cannot vanish in a lifted disk. -/
theorem value (i : Fin g) (t : R) :
    ∃ a : kˣ, (a:k) = (ι (π^(g+1)*t)-1)/(ι (π^(g+1)*t)+1) ∧
      χ (p₀ i t)=QuotientGroup.mk' (powers (2*g+1) k) a := by
  have nz : b + b*ι π*ι (X₀ i t) ≠ 0 := by
    have nz' : ι (1+π*X₀ i t) ≠ 0 := by
      intro e
      have h := congrArg red (hi (e.trans (map_zero ι).symm))
      simp [(ker π).mpr (dvd_refl _)] at h
    simpa only [map_add,map_mul,map_one,mul_add,mul_one,mul_assoc] using
      mul_ne_zero (left_ne_zero_of_mul (ch).ha) nz'
  obtain ⟨a,ha,ev⟩ := VariableSplitSigned.signed_point hβ ne _ _
    ((ch).point (on_curve hξ ι hi (equation surj ker hξ i t))) nz
  refine ⟨a,?_,ev⟩
  rw [ha,map_mul,map_pow,mul_assoc,←mul_sub_one,←mul_add_one,mul_div_mul_left _ _ ne]

#print axioms two
#print axioms value

end
end Proofs.Beal.VariableOrbitProjectTwistPoint
