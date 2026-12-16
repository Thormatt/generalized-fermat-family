module

public import Proofs.Beal.VariableOrbitProjectInitial
public import Proofs.Beal.VariableOrbitProjectTerminal
import Mathlib.Tactic

/-! # Initial coordinates at all cyclotomic disks -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectStart
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectRoots VariableOrbitProjectSimple
open VariableOrbitProjectDiskExist VariableOrbitProjectTerminal
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] {red : R →+* K}
variable {g m : ℕ} [hp : Fact (2*g+1).Prime] {ξ : R}
    [IsAdicComplete (Ideal.span {1-ξ}) R]
    (surj : Function.Surjective red) (ker : ∀ x, red x = 0 ↔ 1-ξ ∣ x)
    (hξ : IsPrimitiveRoot ξ (2*g+1))

/-- At the first disk the constructed point is exactly the specified one. -/
theorem initial (hg : 3 ≤ g) (hm : 2 ≤ m) {i : Fin g} (hi : i.val = 0)
    {v y x : R} (yv : y = ((2*g+1:ℕ):R)^m * v) (point : 4*x^(2*g+1) = y^2-1) :
    ∃ x₀ : R, 4*x₀^(2*g+1) = -1 ∧
      x₀ + x₀*(1-ξ)*abscissa surj ker hξ i (start g (1-ξ) (scale ξ g) m v i) = x ∧
      (1-ξ)^(g+1)*start g (1-ξ) (scale ξ g) m v i = y := by
  have ram := ramification hξ
  have zy : (1-ξ)^(g+1)*start g (1-ξ) (scale ξ g) m v i = y := by
    rw [first hg hm ram v i,ite_eq_left hi,yv]
  have dv : (1-ξ)^2 ∣ ((2*g+1:ℕ):R) := by
    rw [ram]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have rq := (ker _).mpr ((dvd_pow (dvd_refl (1-ξ)) (by decide : 2 ≠ 0)).trans dv)
  obtain ⟨x₀,u,hxu,_,du,hx₀⟩ := VariableOrbitProjectOrigin.move surj ker hp.out.one_lt rq
    hm (show ((2*g+1:ℕ):R)^m ∣ y from ⟨v,yv⟩) point
  have eu : u^(2*g+1) = 1-((1-ξ)^(g+1)*start g (1-ξ) (scale ξ g) m v i)^2 := by
    rw [hxu,mul_pow,←mul_assoc,hx₀,neg_one_mul] at point
    rw [zy,←neg_sub,←point,neg_neg]
  have du' := (dvd_pow dv (by omega : 2*m-1 ≠ 0)).trans du
  have eq := VariableOrbitProjectInitial.identify surj ker hξ hi du' eu
  refine ⟨x₀,hx₀,?_,zy⟩
  rw [hxu,←eq,mul_add,mul_one,mul_assoc]

/-- On every other disk the initial point lies on the branch locus. -/
theorem other {i : Fin g} (hi : i.val ≠ 0) (x₀ v : R) (m : ℕ) :
    start g (1-ξ) (scale ξ g) m v i = 0 ∧
      x₀ + x₀*(1-ξ)*abscissa surj ker hξ i (start g (1-ξ) (scale ξ g) m v i) = x₀*ξ^i.val := by
  refine ⟨off hi _ _ _ _,?_⟩
  rw [off hi,at_zero,←translate ξ i.val,mul_add,mul_one,mul_assoc]

#print axioms initial
#print axioms other

end
end Proofs.Beal.VariableOrbitProjectStart
