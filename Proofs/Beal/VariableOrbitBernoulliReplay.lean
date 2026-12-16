module

public import Proofs.Beal.VariableOrbitBernoulliLarge
import Mathlib.Tactic

/-! # Four explicit residue conditions and a rational numerator -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliReplay
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitCompositeFamily (Tests)
open VariableOrbitBernoulliNumerator (B single)
open VariableOrbitFilteredSieve (Exceptional)
open VariableOrbitUniversalTrace (Pass)
open VariableOrbitUniversalCyclotomic (Visible)
open VariableOrbitJacobiAxisFold (score)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)
open VariableOrbitSafeTrace (moment)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "d₀" => orderOf (q:ZMod p)
open VariableOrbitRayShiftScalar (fermat)
open VariableOrbitSlopeQuotient (π)
open VariableOrbitSlopeCarry (δ read)

def Clean (q : ℕ) (z : ZMod (q^2)) : Prop :=
  (-π q z)^(q/2)=1 ∧ (fermat 2 q:ZMod q)≠0 ∧ δ q z≠0 ∧
    (π q z-1)*fermat 2 q + δ q z ≠ 0

instance (q : ℕ) (z : ZMod (q^2)) : Decidable (Clean q z) := by unfold Clean;infer_instance

variable (large : 7≤q) (lt : q<p) (loc : Clean q p)
include lt loc

theorem local_data : legendreSym q (-(p:ℤ))=1 ∧ Exceptional p q := by
  obtain ⟨qr,two,axis,ram⟩ := loc
  have cop := (Nat.coprime_primes hp.out hq.out).mpr lt.ne'
  have nz : (↑(-(p:ℤ)):ZMod q)≠0 := by
    rw [Int.cast_neg,Int.cast_natCast]
    exact neg_ne_zero.mpr (VariableOrbitUniversalCut.prime_ne lt.ne')
  have e : (p:ZMod (q^2))^q-p=(q:ZMod (q^2))*(p*fermat p q) := by
    have eq : (p:ZMod (q^2))^q=(p:ZMod (q^2))^(q-1)*p := by
      rw [←pow_succ,Nat.sub_add_cancel hq.out.one_le]
    rw [eq,VariableOrbitUniversalScalar.expansion cop hp.out.pos];ring
  rw [map_natCast] at qr
  rw [read e,map_mul,map_natCast,map_natCast] at axis
  rw [read e,map_mul,map_natCast,map_natCast] at ram
  refine ⟨?_,fun z => (two z).elim,fun z => ((mul_ne_zero_iff.mp axis).2 z).elim,
    fun z => (ram z).elim⟩
  rw [legendreSym.eq_one_iff q nz,ZMod.euler_criterion q nz,Int.cast_neg,Int.cast_natCast]
  exact qr

include large
variable (mod : p%4=3) (tr : moment p q≠0)
include mod tr

theorem exact_test (long : Odd d₀ → q ≤ d₀) :
    Tests p q ↔ ¬ (q:ℤ)∣(B p q).num := by
  obtain ⟨sym,ex⟩ := local_data lt loc
  rw [VariableOrbitBernoulliLarge.criterion large lt long,
    VariableOrbitBernoulliLarge.axis large lt mod tr,and_iff_left sym,and_iff_right ex]

theorem geometric (size : q^(q-2)≤(q-1)*p) :
    Tests p q ↔ ¬ (q:ℤ)∣(B p q).num := by
  obtain ⟨sym,ex⟩ := local_data lt loc
  rw [VariableOrbitBernoulliLarge.symbol large lt size mod tr,and_iff_left sym,and_iff_right ex]

theorem integer (laws : Laws) (size : q^(q-2)≤(q-1)*p) (ok : ¬ (q:ℤ)∣(B p q).num) :
    Excluded p q :=
  VariableOrbitCompositeFamily.integer laws ((geometric large lt loc mod tr size).mpr ok)

#print axioms local_data
#print axioms exact_test
#print axioms geometric
#print axioms integer

end
end Proofs.Beal.VariableOrbitBernoulliReplay
