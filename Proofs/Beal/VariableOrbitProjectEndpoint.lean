module

public import Proofs.Beal.VariableOrbitProjectChain
public import Proofs.Beal.VariableSplitLambdaPower
import Mathlib.Tactic

/-! # A projected local power gives a nontrivial signed endpoint without a torsion bound -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectEndpoint
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableSplitThirdChain (D)
open VariableOrbitProjectKernel (Cyclic norm compatible commute)
open VariableOrbitProjectChain (compare)

variable {J H L : Type*} [CommGroup J] [CommGroup H] [CommGroup L]
  {ρ φ : J →* J} {χ : J →* H} {q d : ℕ}

theorem rotation (c : Function.Commute ρ φ) : Function.Commute ρ (D φ) := by
  intro x
  change ρ (x/φ x)= ρ x/φ (ρ x)
  rw [map_div,c x]

theorem signed [Fact q.Prime] (cy : Cyclic q d ρ φ) (orbit : ∀ x, ∏ i ∈ range q, ρ^[i] x=1)
    (inv : ∀ x, χ (ρ x)=χ x) (m : ℕ) (A : J) :
    ∃ y : J, (D ρ)^[(q-1)*m] y = D φ (A^(q^m : ℕ)) ∧ norm φ d y=1 ∧
       χ y = χ (D φ A)^((-1:ℤ)^m) := by
  let ψ := χ.comp (D φ)
  have respect (x : J) : ψ (ρ x)=ψ x := by
    simp only [ψ,MonoidHom.comp_apply,←rotation cy.comm x,inv]
  obtain ⟨B,h,k⟩ := VariableSplitLambdaPower.convert_power ρ orbit ψ respect m A
  exact ⟨D φ B,by rw [(commute (rotation cy.comm)).iterate_left _ B,h],cy.project B,k⟩

theorem endpoint [Fact q.Prime] (cy : Cyclic q d ρ φ) (orbit : ∀ x, ∏ i ∈ range q, ρ^[i] x=1)
    (inv : ∀ x, χ (ρ x)=χ x) {m : ℕ} {P R A : J}
    (lift : A^(q^m:ℕ)=P/R) (two : R^2=1) (digit : χ (D φ (A^2)) ≠ 1) :
    ∃ y : J, (D ρ)^[(q-1)*m] y = D φ (P^2) ∧ norm φ d y=1 ∧ χ y ≠ 1 := by
  obtain ⟨y,div,proj,ev⟩ := signed cy orbit inv m (A^2)
  rw [pow_right_comm,lift,div_pow,two,div_one] at div
  refine ⟨y,div,proj,?_⟩
  rw [ev]
  rcases Nat.even_or_odd m with e|o
  · rwa [e.neg_one_pow,zpow_one]
  rwa [o.neg_one_pow,zpow_neg,zpow_one,ne_eq,inv_eq_one]

theorem prior {τ ψ : L →* L} {f : L →* J} (turn : Function.Semiconj f τ ρ)
    (frob : Function.Semiconj f ψ φ) (cy : Cyclic q d ρ φ)
    (inv : ∀ x, χ (ρ x)=χ x) {x : L} {y : J} {n m : ℕ} (short : n<m)
    (proj : norm ψ d x=1) (localProj : norm φ d y=1)
    (eq : f ((D τ)^[n] x)=(D ρ)^[m] y) : χ (f x)=1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le short
  rw [show n+1+k=n+(k+1) by omega] at eq
  rw [compare turn frob cy proj localProj eq,Function.iterate_succ_apply']
  change χ ((D ρ)^[k] y / ρ ((D ρ)^[k] y)) = 1
  rw [map_div,inv,div_self']

#print axioms endpoint
#print axioms prior

end
end Proofs.Beal.VariableOrbitProjectEndpoint
