module

public import Proofs.Beal.VariableOrbitProjectLocalPoint
public import Proofs.Beal.VariableOrbitProjectTerminal
import Mathlib.Tactic

/-! # An exact local q-division with prescribed leading coefficients on every disk -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectDivision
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
open VariableOrbitProjectLocalPoint (P A signed)
open VariableOrbitProjectSimple (scale)
local notation "p₀" => P surj ker hξ ι hi hb
local notation "A₀" => A surj ker hξ ι hi hb

omit hp in
theorem correction {H : Type*} [CommGroup H] {I : Type*} [Fintype I]
    {u w r : I → H} (two : ∀ i, r i ^ 2=1) (e : (∏ i, u i)^(2*g+1) = ∏ i, w i) :
    (∏ i, u i / r i)^(2*g+1)=∏ i, w i / r i := by
  have h : (∏ i, r i)^(2*g+1) = ∏ i, r i := by
    rw [pow_succ,pow_mul,←Finset.prod_pow]
    simp only [two,Finset.prod_const_one,one_pow,one_mul]
  rw [Finset.prod_div_distrib,Finset.prod_div_distrib,div_pow,e,h]

theorem division : VariableOrbitProjectIterate.Division g π (scale ξ g) red A₀ := by
  intro s deep W
  obtain ⟨U,lead,pr⟩ := VariableOrbitProjectGeometric.principal surj ker hξ deep ι hi W
  refine ⟨U,lead,?_⟩
  let u := fun i => π^s * U i
  let w := fun i => π^(s+2*g) * W i
  obtain ⟨z,hz⟩ := pr (fun i => X₀ i (u i)) (fun i => X₀ i (w i))
    (fun i => ⟨residue surj ker hξ _ _,equation surj ker hξ _ _⟩)
    (fun i => ⟨residue surj ker hξ _ _,equation surj ker hξ _ _⟩)
  apply correction (VariableOrbitProjectLocalPoint.two surj ker hξ ι hi hb)
  exact VariableOrbitProjectRelation.divide ch
    (fun i => on_curve hξ ι hi (equation surj ker hξ i (u i)))
    (fun i => on_curve hξ ι hi (equation surj ker hξ i (w i)))
    (fun i => simple hξ (VariableOrbitProjectCyclotomic.one ker) ι hi
      (residue surj ker hξ i (w i))) hz

theorem iterate {m : ℕ} (hg : 3≤g) (hm : 2≤m) (v : R) :
    ∃ u : Fin g → R,
      A₀ u ^ ((2*g+1)^(m-1)) = A₀ (VariableOrbitProjectTerminal.start g π (scale ξ g) m v) ∧
      ∀ i, ∃ z : R, π^(g+1)*u i = π^(2*g)*z ∧
        red z = if i.val=0 then red (scale ξ g) * red v else 0 := by
  have one := VariableOrbitProjectCyclotomic.one ker
  let _ := VariableOrbitProjectSimple.char hξ one
  exact VariableOrbitProjectTerminal.terminal hg hm (VariableOrbitProjectSimple.scale_ne one)
    (division surj ker hξ ι hi hb) v

#print axioms division
#print axioms iterate

end
end Proofs.Beal.VariableOrbitProjectDivision
