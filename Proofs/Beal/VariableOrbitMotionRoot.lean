module

public import Proofs.Beal.VariableSplitTameCyclic
import Mathlib.Tactic

/-! # Local action on a Kummer generator -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionRoot
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization
variable {q : ℕ} [hq : Fact q.Prime]
    {E L K : Type*} [Field E] [Field L] [Field K] [Algebra E L]
    {ζ u : E} {x : L} (τ : Gal(L/E)) (f : L →+* K) (Φ : K →+* K)
local notation "e" => algebraMap E L

theorem ratio (root : x^q=e u) (nx : x≠0) (moved : τ x ≠ x) :
    IsPrimitiveRoot (τ x/x) q := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime _ ((div_eq_one_iff_eq nx).not.mpr moved)
  rw [div_pow,←map_pow,root,τ.commutes,div_self (root ▸ pow_ne_zero q nx : e u≠0)]

theorem values (hz : IsPrimitiveRoot ζ q) (root : x^q=e u) (nx : x≠0)
    (i : ℕ) : (τ^i) x=(τ x/x)^i*x := by
  have pow : (τ x/x)^q=1 := by
    rw [div_pow,←map_pow,root,τ.commutes,div_self (root ▸ pow_ne_zero q nx : e u≠0)]
  obtain ⟨a,_,eq⟩ := (hz.map_of_injective (algebraMap E L).injective).eq_pow_of_pow_eq_one pow
  have fixed : τ (τ x/x)=τ x/x := by rw [←eq,map_pow,τ.commutes]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,fixed,pow_succ,mul_assoc,div_mul_cancel₀ _ nx]

theorem index (hz : IsPrimitiveRoot ζ q) (root : x^q=e u) (nx : x≠0) (moved : τ x ≠ x)
    (base : ∀ v, Φ (f (e v)) = f (e v)) :
    ∃ i : ℕ, i<q ∧ Φ (f x)=f ((τ^i) x) := by
  have nz : f x≠0 := (map_ne_zero _).mpr nx
  have pow : (Φ (f x)/f x)^q=1 := by
    rw [div_pow,←map_pow,←map_pow,root,base,div_self]
    rw [←root,map_pow]
    exact pow_ne_zero q nz
  obtain ⟨i,hi,eq⟩ :=
    ((ratio τ root nx moved).map_of_injective f.injective).eq_pow_of_pow_eq_one pow
  refine ⟨i,hi,?_⟩
  rw [values τ hz root nx,map_mul,map_pow,eq,div_mul_cancel₀ _ nz]

#print axioms index

end
end Proofs.Beal.VariableOrbitMotionRoot
