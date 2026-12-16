module

public import Proofs.Beal.VariableOrbitProjectPairedRatio
import Mathlib.Tactic

/-! # One prime-to-q splitting extension for two ordinary graphs -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectPairedGraph
open Polynomial VariableCover VariableMumford VariableGraph VariableLocalization
open VariableFunctionNormTransfer VariableOrbitProjectPairedRatio
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500

variable {k : Type*} [Field k] [CharZero k] {q : ℕ} [Fact q.Prime]
    {d : k} [IsDedekindDomain (Cover q d)]

omit [CharZero k] in
theorem factors (L : Type*) [Field L] [Algebra k L] [CharZero L] (nd : d ≠ 0)
    (u v : k[X]) (mon : u.Monic) (cn : u.eval 0 ≠ 0)
    (cv : u ∣ branchPolynomial q (-d) - v^2) (sp : (u.map (algebraMap k L)).Splits) :
    Factors L (graphIdeal q d u v) := by
  let i := algebraMap k L
  obtain ⟨P,np,span,ep⟩ := norm_polynomial L nd u v mon cv sp
  refine ⟨P,(u.map i).roots.map (fun a => (v.map i).eval a),np,span,?_,?_⟩
  · rw [ep]
    simp only [ordinatePoly,rootPoly,Multiset.map_map,Function.comp_def,i]
  intro b hb
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
  exact ⟨a,root_condition L u v mon cv cn ha⟩

variable (σ : k →+* k) (sd : σ d = d)
local notation "M" => classMap q σ sd

theorem coprime [Fact (Odd q)] (u : k[X]) (deg : u.natDegree ≤ q/2) :
    (Module.finrank k (u*u.map σ).SplittingField).Coprime q := by
  apply splitting_coprime
  have := natDegree_mul_le (p:=u) (q:=u.map σ)
  have := natDegree_map_le (p:=u) (f:=σ)
  obtain ⟨n,hn⟩ := (Fact.out : Odd q)
  omega

/-- Splitting is required only for the product of the two abscissa polynomials.
Increasing the multiplicities costs no further field extension. -/
theorem paired (nd : d ≠ 0) (u v : k[X]) (mon : u.Monic) (cn : u.eval 0 ≠ 0)
    (cv : u ∣ branchPolynomial q (-d) - v^2) (n : ℕ) :
    ∃ I : (Ideal (Cover q d))⁰, Factors (u*u.map σ).SplittingField I ∧
      ClassGroup.mk0 I = (ClassGroup.mk0 (graphIdeal q d u v))^(n+1) *
        (M (ClassGroup.mk0 (graphIdeal q d u v)))^n := by
  classical
  let L := (u*u.map σ).SplittingField
  let i := algebraMap k L
  have sp : ((u*u.map σ).map i).Splits := SplittingField.splits _
  rw [Polynomial.map_mul] at sp
  obtain ⟨s,t⟩ := (splits_mul (mon.map i).ne_zero ((mon.map σ).map i).ne_zero).mp sp
  have cn' : (u.map σ).eval 0 ≠ 0 := by
    rw [←map_zero σ,eval_map_apply]
    exact σ.injective.ne cn
  have cv' : u.map σ ∣ branchPolynomial q (-d) - (v.map σ)^2 := by
    simpa only [coe_mapRingHom,Polynomial.map_sub,Polynomial.map_pow,branchPolynomial,
      Polynomial.map_X,map_C,map_neg,Polynomial.map_neg,sd] using map_dvd (mapRingHom σ) cv
  have f := factors L nd u v mon cn cv s
  have g := factors L nd (u.map σ) (v.map σ) (mon.map σ) cn' cv' t
  have eq : M (ClassGroup.mk0 (graphIdeal q d u v)) =
      ClassGroup.mk0 (graphIdeal q d (u.map σ) (v.map σ)) := by
    rw [classMap,ClassGroup.map_mk0]
    exact congrArg ClassGroup.mk0 (Subtype.ext (graph_map σ sd u v))
  refine ⟨_,(f.pow (n+1)).mul (g.pow n),?_⟩
  rw [map_mul,map_pow,map_pow,eq]

#print axioms factors
#print axioms coprime
#print axioms paired

end
end Proofs.Beal.VariableOrbitProjectPairedGraph
