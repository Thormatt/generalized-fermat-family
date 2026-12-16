module

public import Proofs.Beal.VariableOrbitGaussExpansion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic

/-! # Exact valuation from the initial Gauss coefficient -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussOrder
open Finset WithZero IsDedekindDomain
open VariableOrbitGaussLeading VariableOrbitGaussExpansion
noncomputable section
set_option maxHeartbeats 650000

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {q k : ℕ} [hq : Fact q.Prime]
    {c : (ZMod q)ˣ → R} {ξ : R}

omit hq in
theorem divides {n : ℕ} (h : IsPrimitiveRoot ξ (n+1)) :
    (ξ-1)^n ∣ ((n+1:ℕ):R) := by
  have d := prod_dvd_prod_of_dvd (s:=range n) (fun _ => ξ-1)
    (fun j => ξ^(j+1)-1) (fun j _ => sub_one_dvd_pow_sub_one ξ (j+1))
  rw [prod_const,card_range] at d
  rw [Nat.cast_add_one,← h.prod_pow_sub_one_eq_order]
  exact dvd_mul_of_dvd_right d _

theorem ramified (P : HeightOneSpectrum R)
    (first : P.intValuation (ξ-1) = exp (-1:ℤ)) (hξ : ξ^q=1) :
    ξ-1 ∈ P.asIdeal ∧ (q:R) ∈ P.asIdeal^(q-1) := by
  have small := (P.intValuation_lt_one_iff_mem (ξ-1)).mp (by rw [first];simp)
  refine ⟨small,?_⟩
  have prim : IsPrimitiveRoot ξ q := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    refine ((Nat.dvd_prime hq.out).mp (orderOf_dvd_of_pow_eq_one hξ)).resolve_left ?_
    intro e
    have he := IsPrimitiveRoot.one_right_iff.mp (IsPrimitiveRoot.iff_orderOf.mpr e)
    rw [he,sub_self,map_zero] at first
    exact exp_ne_zero first.symm
  have e : q-1+1=q := Nat.sub_add_cancel hq.out.one_lt.le
  have d := divides (n:=q-1) (ξ:=ξ) (by rwa [e])
  rw [e] at d
  exact Ideal.mem_of_dvd _ d (Ideal.pow_mem_pow small _)

theorem read (P : HeightOneSpectrum R) {u z : R}
    (first : P.intValuation (ξ-1) = exp (-1:ℤ))
    (nu : u ∉ P.asIdeal) (e : z-u*(ξ-1)^k ∈ P.asIdeal^(k+1)) :
    P.intValuation z = exp (-(k:ℤ)) := by
  have val : P.intValuation (u*(ξ-1)^k) = exp (-(k:ℤ)) := by
    rw [map_mul,HeightOneSpectrum.intValuation_eq_one_iff.mpr nu,one_mul,map_pow,first,
      ← exp_nsmul,nsmul_eq_mul]
    simp
  have b := (P.intValuation_le_pow_iff_mem _ _).mpr e
  refine (P.intValuation.map_eq_of_sub_lt ?_).trans val
  rw [val]
  exact b.trans_lt (exp_lt_exp.mpr (by omega))

#print axioms ramified
#print axioms read
end
end Proofs.Beal.VariableOrbitGaussOrder
