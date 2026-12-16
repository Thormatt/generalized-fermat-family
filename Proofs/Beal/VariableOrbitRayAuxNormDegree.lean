module

public import Proofs.Beal.VariableOrbitRayAuxNormOrder
public import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic

/-! # A Chebyshev certificate for minimal polynomials of real labels -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxNormDegree
noncomputable section
set_option maxHeartbeats 600000
open Polynomial

variable {p ℓ f : ℕ} [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]
local notation "F" => ZMod ℓ
local notation "P" => ZMod p

open VariableOrbitRayAuxNormOrder

/-- Twice the Chebyshev polynomial evaluated at `(2-X)/2`, written
without division by two. -/
def tracePoly (ℓ : ℕ) : ℕ → (ZMod ℓ)[X]
  | 0 => 2
  | 1 => 2-X
  | n+2 => (2-X)*tracePoly ℓ (n+1) - tracePoly ℓ n

def step (ℓ n : ℕ) : (ZMod ℓ)[X] := 2 - tracePoly ℓ n

variable {L M : Type*} [Field L] [Algebra (ZMod ℓ) L] [Field M]
    {d : L} {z : M}

theorem trace_eval (ι : L →+* M) (hd : ι d = delta z) (nz : z≠0) (n : ℕ) :
    ι (aeval d (tracePoly ℓ n)) = z^n + (z⁻¹)^n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [tracePoly,map_ofNat,map_ofNat,pow_zero,pow_zero,one_add_one_eq_two]
  | one => rw [tracePoly,map_sub,map_sub,map_ofNat,map_ofNat,aeval_X,hd,delta,
    sub_sub_cancel,pow_one,pow_one]
  | more n hn hs =>
    rw [tracePoly,map_sub,map_sub,map_mul,map_mul,map_sub,map_sub,map_ofNat,
      aeval_X,map_ofNat,hd,delta,sub_sub_cancel,hn,hs]
    rw [pow_succ z (n+1),pow_succ (z⁻¹) (n+1),pow_succ z n,pow_succ (z⁻¹) n]
    linear_combination (z^n + (z⁻¹)^n) * (mul_inv_cancel₀ nz)

theorem step_eval (ι : L →+* M) (hd : ι d = delta z) (nz : z≠0) (n : ℕ) :
    ι (aeval d (step ℓ n)) = delta (z^n) := by
  rw [step,map_sub,map_ofNat,map_sub,map_ofNat,trace_eval ι hd nz,delta,inv_pow]

theorem solve [IsAlgClosed M] (d : M) : ∃ z : M, z≠0 ∧ d = delta z := by
  have deg : (C (1:M)*X^2 + C (d-2)*X + C 1).degree ≠ 0 := by
    rw [degree_quadratic (by exact one_ne_zero)]
    norm_num
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ deg
  simp only [IsRoot,eval_add,eval_mul,eval_pow,eval_C,eval_X,one_mul] at hz
  have ne : z≠0 := by intro h; simp [h] at hz
  refine ⟨z,ne,?_⟩
  rw [delta]
  field_simp
  linear_combination hz

/-- Test the initial polynomial at any one of its roots. A root in the
ground extension suffices, even if the primitive root is only in a larger field. -/
theorem lift [IsAlgClosed M] (ι : L →+* M) {G : F[X]} (dv : G ∣ step ℓ p)
    (c : G.coeff 0 ≠ 0) (root : aeval d G = 0) :
    ∃ z : M, IsPrimitiveRoot z p ∧ ι d = delta z := by
  have nd : d ≠ 0 := by
    intro eq
    rw [eq,←coeff_zero_eq_aeval_zero'] at root
    exact c ((algebraMap F L).injective (root.trans (map_zero (algebraMap F L)).symm))
  obtain ⟨z,nz,hd⟩ := solve (ι d)
  have hv := map_dvd (aeval d) dv
  rw [root,zero_dvd_iff] at hv
  have eq : delta (z^p) = delta 1 := by
    rw [←step_eval (ℓ:=ℓ) ι hd nz,hv,map_zero]
    simp [delta]
    ring
  have pow : z^p = 1 := by
    simpa only [inv_one,or_self] using (same (pow_ne_zero _ nz) one_ne_zero).mp eq
  have ne : z ≠ 1 := by
    intro h
    apply nd
    apply ι.injective
    rw [hd,h,map_zero]
    simp [delta]
    ring
  exact ⟨z, IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime pow ne),hd⟩

theorem minimal (ι : L →+* M) (hd : ι d = delta z) (hz : IsPrimitiveRoot z p)
    (first : First p ℓ f) {G : F[X]} (mon : G.Monic) (size : G.natDegree = f)
    (root : aeval d G = 0) : minpoly F d = G := by
  have hi : IsIntegral F d := ⟨G,mon,root⟩
  symm
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) mon (minpoly.dvd _ d root) ?_
  rw [VariableOrbitRayAuxNormOrder.degree ι hd hz hi first,size]

theorem irreducible (first : First p ℓ f) {G : F[X]} (mon : G.Monic)
    (size : G.natDegree = f) (dv : G ∣ step ℓ p) (c : G.coeff 0 ≠ 0) :
    Irreducible G := by
  have deg : G.degree ≠ 0 := by
    rw [degree_eq_natDegree mon.ne_zero,size]
    exact ne_of_gt (WithBot.coe_lt_coe.mpr first.1)
  obtain ⟨d,root⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure F) _ deg
  obtain ⟨z,hz,hd⟩ := lift (RingHom.id _) dv c root
  rw [←minimal _ hd hz first mon size root]
  exact minpoly.irreducible (show IsIntegral F d from ⟨G,mon,root⟩)

#print axioms step_eval
#print axioms lift
#print axioms minimal
#print axioms irreducible

end
end Proofs.Beal.VariableOrbitRayAuxNormDegree
