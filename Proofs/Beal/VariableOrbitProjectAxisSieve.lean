module

public import Proofs.Beal.VariableOrbitProjectAxisResidues
public import Proofs.Beal.VariableOrbitProjectAxisNormalize
public import Proofs.Beal.VariableOrbitProjectRestricted
import Mathlib.Tactic

/-! # Reduce the ramified axis sieve to shifted linear powers near the second axis -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectAxisSieve
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableRealFactor VariableUnits
open VariableOrbitRayUnitTransfer (Test)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] {z : K} (hz : IsPrimitiveRoot z p)
variable [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
local notation "δ" => delta hz
local notation "η" => (4-δ)
local notation "Ω" => O K
local notation "ι" => embed K

open VariableAwayFields (Range)
open VariableSlopeSieve (RamifiedSieve)
open VariableOrbitProjectAxisLinear (Data)

def Restricted (q : ℕ) : Prop :=
  ∀ {a b u : ℤ} {k m : ℕ} {Y : Ω}, (p-1)*k+1=q*m →
    IsCoprime a b → a+b=(p:ℤ)^(q-1)*u^q → a+b≠0 → (q:ℤ)^2 ∣ b →
    (p:Ω)^(2*k)*quadratic hz a b=Y^q → False

private theorem axis_or {a b : ℤ} (hab : IsCoprime a b) (ab : (q:ℤ)^2 ∣ a*b) :
    (q:ℤ)^2 ∣ b ∨ (q:ℤ)^2 ∣ a := by
  have pr := Nat.prime_iff_prime_int.mp hq.out
  by_cases ha : (q:ℤ) ∣ a
  · have hb : ¬(q:ℤ) ∣ b := fun h => pr.not_isUnit (hab.isUnit_of_dvd' ha h)
    exact .inr ((pr.coprime_iff_not_dvd.mpr hb).pow_left.dvd_of_dvd_mul_right ab)
  exact .inl ((pr.coprime_iff_not_dvd.mpr ha).pow_left.dvd_of_dvd_mul_left ab)

variable (h : Range p q) (hp7 : 7≤p) (hq5 : 5≤q) (cp : q.Coprime (p-1))
  (slope : ∀ {a b c : ℤ}, Int.gcd (Int.gcd a b) c = 1 → a^p+b^p=c^q → c ≠ 0 →
      VariableSlope.crossDifference q a b = 0)
  (test : Test q hz)

include h hp7 hq5 cp slope test in
theorem of_slope (axis : Restricted hz q) : RamifiedSieve hz q 1 := by
  obtain ⟨k,m,hk⟩ := VariableOrbitProjectRestricted.indices cp
  refine ⟨k,m,hk,?_⟩
  intro a b u hab hs
  rintro ⟨Y,eq⟩
  rw [one_mul] at eq
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have nd := hq.out.coprime_iff_not_dvd.mp cop
  have ht : ¬ (q:ℤ) ∣ (p:ℤ)^(2*k) := fun dv =>
    nd (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow dv))
  have pair := VariableOrbitProjectAxisResidues.eliminate hz hp7 cop test ht hab
    (Y:=Y) (by simpa only [Int.cast_pow,Int.cast_natCast] using eq)
  have ne : a+b≠0 := fun e => pair.1 (e.symm ▸ dvd_zero _)
  obtain ⟨c,hg,he,hc⟩ := VariableOrbitProjectScaled.recover hz
    (hp.out.odd_of_ne_two (by omega)) (hq.out.odd_of_ne_two (by omega)) hk isUnit_one hab hs ne
    (Y:=Y) (by simpa using eq)
  have sum : a+b = (p:ℤ)^((q-1)*1)*u^q := by simpa using hs
  have dv : (q:ℤ)^2 ∣ a*b := by
    rcases VariableScalarLift.integer_branches (by omega : 2<q)
      nd hab (Or.inr rfl) he sum (slope hg he hc) with
      ⟨_,h',_⟩ | ⟨diff,_⟩ | ⟨_,h',_⟩ | ⟨opposite,_⟩
    · exact h'
    · exact (pair.2 diff).elim
    · exact h'
    · exact (pair.1 opposite).elim
  rcases axis_or hab dv with db|da
  · exact axis hk hab hs ne db eq
  have eq' : quadratic hz b a=quadratic hz a b := by unfold quadratic; ring
  rw [add_comm] at hs ne
  exact axis hk hab.symm hs ne da (Y:=Y) (by rw [eq',eq])

include h hp7 hq5 cp slope test in
theorem of_data (classes : VariableQuotient.NoInvertedClasses q K)
    (axis : ∀ {a b : ℤ} {k : ℕ}, IsCoprime a b → (q:ℤ)^2 ∣ b → Data p q k a b z → False) :
    RamifiedSieve hz q 1 := by
  apply of_slope hz h hp7 hq5 cp slope test
  intro a b u k m Y idx hab hs ne db eq
  exact axis hab db (VariableOrbitProjectAxisLinear.of_classes hz
    (hp.out.odd_of_ne_two (by omega)) (hq.out.odd_of_ne_two (by omega))
    ((Nat.coprime_primes hq.out hp.out).mpr h.ne) classes idx hab hs ne eq)

include h hp7 hq5 cp test in
theorem sieve (sound : VariableAwaySlope.Sound p q) {L : ℕ → ℕ}
    (base : VariableOrbitJacobiLinear.Certificate q (-1:(ZMod p)ˣ) L)
    (axis : ∀ {a b : ℤ} {k : ℕ}, IsCoprime a b → (q:ℤ)^2 ∣ b → Data p q k a b z → False) :
    RamifiedSieve hz q 1 := by
  have oq := hq.out.odd_of_ne_two (by omega)
  exact of_data hz h hp7 hq5 cp (VariableOrbitJacobiEnter.slope hz h oq sound base)
    test (VariableOrbitClassInput.of_inverse hz h.odd oq base) axis

#print axioms of_slope
#print axioms of_data
#print axioms sieve

end
end Proofs.Beal.VariableOrbitProjectAxisSieve
