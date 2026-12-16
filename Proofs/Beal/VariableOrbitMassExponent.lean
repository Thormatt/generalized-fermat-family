module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.GroupTheory.Exponent
import Mathlib.Tactic

/-! # Local prime orders inside the exponent of a residue group -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassExponent

variable {n r : ℕ} [NeZero n]

omit [NeZero n] in
theorem positive : 0 < Monoid.exponent (ZMod n)ˣ :=
  Nat.pos_of_dvd_of_pos Group.exponent_dvd_nat_card Nat.card_pos

theorem prime (hr : r.Prime) (dv : r ∣ n) :
    r-1 ∣ Monoid.exponent (ZMod n)ˣ := by
  let _ : Fact r.Prime := ⟨hr⟩
  have h := MonoidHom.exponent_dvd (ZMod.unitsMap_surjective dv)
  rwa [IsCyclic.exponent_eq_card (α:=(ZMod r)ˣ),Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient,Nat.totient_prime hr] at h

theorem bound :
    n.primeFactors.lcm (fun r => r-1) ≤ Monoid.exponent (ZMod n)ˣ := by
  refine Nat.le_of_dvd positive (Finset.lcm_dvd ?_)
  intro r hr
  exact prime (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)

#print axioms positive
#print axioms prime
#print axioms bound

end Proofs.Beal.VariableOrbitMassExponent
