module

public import Proofs.Beal.VariableOrbitGaussOrder
import Mathlib.Tactic

/-! # Stickelberger valuations at the split primes

The exponent k is read from the inverse of the chosen character value in
the residue field. The normalization v(ξ − 1) = exp (−1) gives the
multiplicity at the prime of the full cyclotomic extension.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussDivisor
open IsDedekindDomain WithZero VariableOrbitGaussExpansion
noncomputable section
set_option maxHeartbeats 600000

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {p q k i : ℕ} [hq : Fact q.Prime]
    {c : (ZMod q)ˣ → R} {ξ : R}

theorem index_lt (split : p ∣ q-1) (hi : i<p) : i*((q-1)/p) < q-1 := by
  have h : p*((q-1)/p)=q-1 := Nat.mul_div_cancel' split
  have n : 0<(q-1)/p := Nat.pos_of_ne_zero (fun e => by
    rw [e,mul_zero] at h
    have := hq.out.one_lt
    omega)
  exact (Nat.mul_lt_mul_of_pos_right hi n).trans_eq h

variable (P : HeightOneSpectrum R) (φ : R →+* ZMod q)
    (ker : ∀ x, x ∈ P.asIdeal ↔ φ x=0)
    (first : P.intValuation (ξ-1)=exp (-1:ℤ)) (hξ : ξ^q=1)
    (fixed : ∀ x, (c x)^q=c x)

include ker first hξ fixed

theorem order (residue : ∀ x : (ZMod q)ˣ, φ (c x) * (x:ZMod q)^k=1) (hk : k<q-1) :
    P.intValuation (G q c ξ) = exp (-(k:ℤ)) := by
  obtain ⟨small,ram⟩ := VariableOrbitGaussOrder.ramified P first hξ
  have low := initial P.asIdeal φ ker ram small fixed residue hk
  exact VariableOrbitGaussOrder.read P first
    ((ker _).not.mpr (VariableOrbitGaussLeading.unit φ residue hk)) low

theorem multiplicity_eq (residue : ∀ x : (ZMod q)ˣ, φ (c x) * (x:ZMod q)^k=1)
    (hk : k<q-1) : multiplicity P.asIdeal (Ideal.span {G q c ξ}) = k := by
  have e := order P φ ker first hξ fixed residue hk
  have nz : G q c ξ ≠ 0 := fun h => by rw [h,map_zero] at e; exact exp_ne_zero e.symm
  rw [P.intValuation_eq_exp_neg_multiplicity nz] at e
  simpa using e

/-- The index i refers to the prime where the pth root reduces to t^i. -/
theorem split (hpq : p ∣ q-1) (hi : i<p)
    (residue : ∀ x : (ZMod q)ˣ, φ (c x) * ((x:ZMod q)^((q-1)/p))^i=1) :
    multiplicity P.asIdeal (Ideal.span {G q c ξ}) = i*((q-1)/p) := by
  apply multiplicity_eq P φ ker first hξ fixed _ (index_lt hpq hi)
  intro x
  rw [Nat.mul_comm,pow_mul]
  exact residue x

#print axioms order
#print axioms multiplicity_eq
#print axioms split
end
end Proofs.Beal.VariableOrbitGaussDivisor
