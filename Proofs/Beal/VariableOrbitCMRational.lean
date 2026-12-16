module

public import Proofs.Beal.VariableOrbitCMRefine
public import Proofs.Beal.VariableOrbitCMLineQuadratic
public import Proofs.Beal.VariableOrbitCMFamily
import Mathlib.Tactic

/-! # Use a single rational lifted character in the index-two family -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMRational
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableAwayFields (Range)
open VariableOrbitCMKernel (kernel)
open VariableOrbitCMDeterminant (delta)
open VariableOrbitCMRefine (dimension Simple)
open VariableOrbitCMLine (zero)
open VariableOrbitCMTeich (lift)
open VariableOrbitCMLift (value)
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitUniversalAlgebra (P)
open VariableOrbitRayAuxArtin (Laws)
open scoped Classical
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)
local notation "U" => (ZMod (p*q))ˣ

include h in
theorem tame (cop : (p:ZMod q) ≠ 1) : ¬q ∣ Fintype.card U := by
  rw [ZMod.card_units_eq_totient,
    Nat.totient_mul ((Nat.coprime_primes hp.out hq.out).mpr h.ne.symm),
    Nat.totient_prime hp.out,Nat.totient_prime hq.out]
  have a : q.Coprime (p-1) := by
    refine hq.out.coprime_iff_not_dvd.mpr fun dv => cop ?_
    have z := (ZMod.natCast_eq_zero_iff (p-1) q).mpr dv
    rwa [Nat.cast_sub hp.out.one_le,Nat.cast_one,sub_eq_zero] at z
  have b : q.Coprime (q-1) :=
    (Nat.coprime_self_sub_right hq.out.one_le).mpr (Nat.coprime_one_right _)
  exact hq.out.coprime_iff_not_dvd.mp (a.mul_right b)

theorem criterion (cop : (p:ZMod q) ≠ 1) :
    (¬ q^2 ∣ (delta h).natAbs) ↔
    dimension q (kernel h) = Fintype.card U ∨ Simple q (kernel h) := by
  rw [←VariableOrbitCMRefine.criterion _ (tame h cop),delta,
    VariableOrbitCMKernel.matrix_eq,←Int.natAbs_dvd_natAbs]
  simp

theorem multiple (cop : (p:ZMod q) ≠ 1)
    (loss : dimension q (kernel h) + 2 ≤ Fintype.card U) :
    q^2 ∣ (delta h).natAbs := by
  by_contra nd
  rcases (criterion h cop).mp nd with e|⟨e,_⟩ <;> omega

theorem single (cop : (p:ZMod q) ≠ 1)
    (rank : dimension q (kernel h) + 1 = Fintype.card U)
    (χ : U →* (ZMod q)ˣ) (hz : zero (kernel h) χ) :
    q^2 ∣ (delta h).natAbs ↔ value (kernel h) ((lift q).comp χ) = 0 := by
  rw [←VariableOrbitCMLift.criterion _ _ rank (tame h cop)
      (VariableOrbitCMTeich.zero _ χ hz),
      delta,VariableOrbitCMKernel.matrix_eq,←Int.natAbs_dvd_natAbs]
  simp

theorem forced (odd : Odd q) (cop : (p:ZMod q) ≠ 1) (gcd : Nat.gcd (p-1) (q-1) = 2)
    (dv : q ∣ (delta h).natAbs) (nd : ¬q^2 ∣ (delta h).natAbs) :
    p%4=3 ∧ ∃ χ : U →* (ZMod q)ˣ, zero (kernel h) χ ∧
      value (kernel h) ((lift q).comp χ) ≠ 0 ∧
      ∀ v : U, ZMod.unitsMap (dvd_mul_left q p) v = 1 →
        (χ v:ZMod q) = (legendreSym p ((v:ZMod (p*q)).val:ℤ) : ZMod q) := by
  rcases (criterion h cop).mp nd with full|⟨_,χ,hz,ne⟩
  · exfalso
    apply (VariableOrbitCMRefine.full (kernel h) (q:=q)).mp full
    rw [←Int.natAbs_dvd_natAbs]
    simpa only [delta,VariableOrbitCMKernel.matrix_eq,Int.natAbs_natCast] using dv
  have f := VariableOrbitCMLineQuadratic.forced h gcd χ odd hz
  exact ⟨f.1,χ,hz,ne,f.2⟩

theorem integer (laws : Laws) (a : Preliminary p q) (real : row p q (q-1) ∣ P p q)
    (rank : dimension q (kernel a.h) = Fintype.card U ∨ Simple q (kernel a.h)) :
    VariableMultiples.Excluded p q := by
  intro b c d nz prim
  exact VariableOrbitCMFamily.integer laws ⟨a,real,(criterion a.h a.cop).mpr rank⟩ nz prim

#print axioms criterion
#print axioms multiple
#print axioms single
#print axioms forced
#print axioms integer

end
end Proofs.Beal.VariableOrbitCMRational
