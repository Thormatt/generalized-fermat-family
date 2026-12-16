module

public import Proofs.Beal.VariableOrbitProjectInitial
public import Proofs.Beal.VariableOrbitProjectTerminal
import Mathlib.Tactic

/-! # Moving a possibly nonintegral abscissa to the initial disk -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectTwistOrigin
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectDiskExist (abscissa equation residue)
open VariableOrbitProjectSimple (scale ramification)
open VariableOrbitProjectTerminal (start)
variable {R K k : Type*} [CommRing R] [IsDomain R] [Field K] [Field k]
    {g : ℕ} [hp : Fact (2*g+1).Prime] {ξ : R} {red : R →+* K}
    [IsAdicComplete (Ideal.span {1-ξ}) R]
    (surj : Function.Surjective red) (ker : ∀ a, red a=0 ↔ 1-ξ ∣ a)
    (hξ : IsPrimitiveRoot ξ (2*g+1)) (ι : R →+* k) {β d : k} (hβ : β^2=d)
local notation "π" => 1-ξ
local notation "X₀" => abscissa surj ker hξ

include hβ in
theorem initial {m : ℕ} (hg : 3 ≤ g) (hm : 2 ≤ m) {i : Fin g} (hi : i.val=0)
    {v y : R} {x : k} (yv : y=((2*g+1:ℕ):R)^m*v)
    (point : x^(2*g+1) = (β*ι y)^2-d) :
    let W := start g π (scale ξ g) m v
    ∃ b : k, b^(2*g+1) = -d ∧ b + b*ι π*ι (X₀ i (W i)) = x ∧ π^(g+1)*W i = y := by
  intro W
  have ram := ramification hξ
  have depth : π^(g+1)*W i=y := by
    rw [show W=start g π (scale ξ g) m v from rfl,
      VariableOrbitProjectTerminal.first hg hm ram,ite_eq_left hi,yv]
  have dv : π^2 ∣ ((2*g+1:ℕ):R) := by
    rw [ram]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have rq := (ker _).mpr ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans dv)
  obtain ⟨w,unit,dw,eq⟩ := VariableOrbitProjectOrigin.diagonal surj ker hp.out.one_lt rq
    hm (show ((2*g+1:ℕ):R)^m ∣ y from ⟨v,yv⟩)
  have clear : π^2 ∣ w-1 := (dvd_pow dv (by omega : 2*m-1≠0)).trans dw
  have z := VariableOrbitProjectInitial.identify surj ker hξ hi clear
    (w:=W i) (by rw [eq,depth])
  have nw := (unit.map ι).ne_zero
  refine ⟨x/ι w,?_,?_,depth⟩
  · rw [div_pow,div_eq_iff (pow_ne_zero _ nw),←map_pow,eq,map_sub,map_one,map_pow,
      point,mul_pow,hβ]
    ring
  · rw [mul_assoc,←map_mul]
    rw [show x/ι w+x/ι w*ι (π*X₀ i (W i))=x/ι w*ι (1+π*X₀ i (W i)) by
      rw [map_add,map_one,mul_add,mul_one],z,div_mul_cancel₀ _ nw]

#print axioms initial

end
end Proofs.Beal.VariableOrbitProjectTwistOrigin
