module

public import Proofs.Beal.VariableOrbitOddStrongExamples
public import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-! # Transport of the exact valuation to the Fermat exponent -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddStrongLift
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {p r : ℕ} {a b : ℤ}

theorem split (hp : Odd p) (lp : 2<p) (hr : r.Prime) (e : r%p=1) :
    Odd r ∧ ∃ k : ℕ, r-1=p*k ∧ Even k ∧ ¬r∣k := by
  have top : p ≤ r := by
    by_contra! small
    rw [Nat.mod_eq_of_lt small] at e
    exact hr.ne_one e
  have ro := hr.odd_of_ne_two (by omega)
  have eq := Nat.mod_add_div r p
  rw [e] at eq
  have h : r-1=p*(r/p) := by omega
  refine ⟨ro,r/p,h,?_,?_⟩
  · have ev : Even (p*(r/p)) := by
      rw [←h]
      obtain ⟨v,hv⟩ := ro
      exact ⟨v,by omega⟩
    exact (Nat.even_mul.mp ev).resolve_left (Nat.not_even_iff_odd.mpr hp)
  intro d
  have t : r ∣ r-1 := h.symm ▸ dvd_mul_of_dvd_right d p
  exact (Nat.not_dvd_of_pos_of_lt (by omega : 0<r-1) (by omega : r-1<r)) t

theorem left (hr : r.Prime) (cop : IsCoprime a b)
    (div : (r:ℤ)∣a^p+b^p) : ¬(r:ℤ)∣a^p := by
  intro h
  have ir := Nat.prime_iff_prime_int.mp hr
  exact ir.not_isUnit (cop.isUnit_of_dvd' (ir.dvd_of_dvd_pow h)
    (ir.dvd_of_dvd_pow ((dvd_add_right h).mp div)))

theorem lift (hp : Odd p) (lp : 2<p) (hr : r.Prime) (e : r%p=1)
    (cop : IsCoprime a b) (div : (r:ℤ)∣a^p+b^p) :
    multiplicity (r:ℤ) (a^(r-1)-b^(r-1)) = multiplicity (r:ℤ) (a^p+b^p) := by
  obtain ⟨ro,k,eq,ev,nd⟩ := split hp lp hr e
  have t := Int.emultiplicity_pow_sub_pow hr ro
    (show (r:ℤ)∣a^p- -(b^p) by rwa [sub_neg_eq_add]) (left hr cop div) k
  rw [sub_neg_eq_add,ev.neg_pow,emultiplicity_eq_zero.mpr nd,add_zero,←pow_mul,←pow_mul,←eq] at t
  exact multiplicity_eq_of_emultiplicity_eq t

#print axioms split
#print axioms lift

end
end Proofs.Beal.VariableOrbitOddStrongLift
