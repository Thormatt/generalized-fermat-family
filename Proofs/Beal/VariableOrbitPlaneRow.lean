module

public import Proofs.Beal.VariableOrbitPlaneWitness
public import Proofs.Beal.VariableOrbitPlaneBudget
public import Proofs.Beal.VariableOrbitMassIndex
public import Proofs.Beal.VariableOrbitMassHeight
import Mathlib.Tactic

/-! # Cost of one odd row for primes on either side of p -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneRow
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableOrbitBridgeLoss (Bad)
open VariableOrbitMassNonzero (Norm)
open VariableOrbitBernoulliNumerator (primitive)
variable {p n B : ℕ} [hp : Fact p.Prime]
local notation "h₀" => ((p-1)/2 : ℕ)

/-- No common upper bound on the right primes is needed here. -/
theorem loss (large : 2<p) (odd : Odd n) (S : Finset ℕ)
    (gt : ∀ q ∈ S, 2 < q ∧ p ≤ q^2 ∧ p ≠ q) (lt : ∀ q ∈ S, n < q)
    (big : ∀ q ∈ S, p-1 ≤ B * orderOf (q:ZMod (p-1))) :
    (Bad p n S).card ≤ (Nat.divisors h₀).card * (B*(4*n+1)) := by
  let g := (primitive p).choose
  have gen : orderOf g=p-1 := (primitive p).choose_spec
  let shape (d : ℕ) := ∃ m : ℕ, Odd m ∧ h₀=d*m
  let U (d : ℕ) := S.filter fun q : ℕ => q.Prime ∧ shape d ∧
    (q:ℤ)^orderOf (q:ZMod (2*d)) ∣ Norm g n d
  have sub : Bad p n S ⊆ (Nat.divisors h₀).biUnion U := by
    intro q h
    obtain ⟨mem,inst,bad⟩ := mem_filter.mp h
    let _ : Fact q.Prime := inst
    obtain ⟨high,_,ne⟩ := gt q mem
    obtain ⟨d,_,⟨m,mo,hm⟩,dv⟩ := VariableOrbitPlaneWitness.witness large high ne
      gen odd (lt q mem) bad
    exact mem_biUnion.mpr ⟨d,Nat.mem_divisors.mpr ⟨⟨m,hm⟩,by omega⟩,
      mem_filter.mpr ⟨mem,inst.out,⟨m,mo,hm⟩,dv⟩⟩
  apply le_trans ((card_le_card sub).trans card_biUnion_le)
  rw [←smul_eq_mul,←sum_const]
  refine sum_le_sum fun d hd => ?_
  by_cases ok : shape d
  · have dv := (Nat.mem_divisors.mp hd).1
    have pos := Nat.pos_of_dvd_of_pos dv (by omega)
    have two : 2*d ∣ p-1 := by
      have op := hp.out.odd_of_ne_two large.ne'
      rw [Nat.odd_iff] at op
      have e : 2*h₀=p-1 := by omega
      exact (Nat.mul_dvd_mul_left 2 dv).trans (dvd_of_eq e)
    apply VariableOrbitPlaneBudget.count _ (fun q => orderOf (q:ZMod (2*d))) pos
      (by omega : 1 < max p n) (VariableOrbitMassNonzero.nonzero large gen odd ok)
      (VariableOrbitMassHeight.bound g odd.pos pos le_rfl)
    · intro q h
      obtain ⟨mem,pr,_,power⟩ := mem_filter.mp h
      have small := (lt q mem).le.trans (Nat.le_self_pow (by decide : 2≠0) q)
      exact ⟨pr,max_le (gt q mem).2.1 small,power⟩
    intro q h
    exact VariableOrbitMassIndex.index (by omega) two (big q (mem_filter.mp h).1)
  · have none : U d=∅ := eq_empty_iff_forall_notMem.mpr fun _ h => ok (mem_filter.mp h).2.2.1
    rw [none,card_empty]
    exact Nat.zero_le _

#print axioms loss

end
end Proofs.Beal.VariableOrbitPlaneRow
