module

public import Proofs.Beal.VariableOrbitOddMomentSeven
public import Proofs.Beal.VariableOrbitOddMomentFive
public import Proofs.Beal.VariableOrbitOddMomentReplay
import Mathlib.Tactic

/-! # Two more uniform initial slopes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentPrimes
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddReady (Cross)
variable {p : ℕ} [hp : Fact p.Prime]

theorem five (lt : 5<p) (ne : p%5≠1) (ok : (p+1)%25≠0) : Cross p 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let R := AlgebraicClosure (ZMod 5)
  let _ : NeZero (p:ZMod 5) := ⟨VariableOrbitOddMomentLinear.p_ne lt⟩
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot R p
  apply VariableOrbitOddCharacter.from_readings (R:=R) lt (by decide)
  exact (fun l d => VariableOrbitOddMomentFive.test hw lt ne ok l d)

theorem seven (lt : 7<p) (ne : p%7≠1) (ok : (p+1)%49≠0) : Cross p 7 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let R := AlgebraicClosure (ZMod 7)
  let _ : NeZero (p:ZMod 7) := ⟨VariableOrbitOddMomentLinear.p_ne lt⟩
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot R p
  apply VariableOrbitOddCharacter.from_readings (R:=R) lt (by decide)
  exact (fun l d => VariableOrbitOddMomentSeven.test hw lt ne ok l d)

omit hp in
theorem bounds {q : ℕ} (h : VariableSlope.ScalarTests p q)
    (odd : Odd q) (cycle : ((2:ZMod (q^2))^(q-1))^q=1) :
    p%q≠1 ∧ (p+1)%(q^2)≠0 := by
  constructor
  · intro e
    obtain ⟨k,hk⟩ : q∣p-1 := by
      have a := Nat.mod_add_div p q
      rw [e] at a
      exact ⟨p/q,by omega⟩
    apply h.diagonal
    rw [pow_right_comm,hk,pow_mul,cycle,one_pow]
  intro e
  have eq : (p:ZMod (q^2)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [←Nat.cast_one (R:=ZMod (q^2)),←Nat.cast_add,ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero e
  apply h.axis
  rw [eq]
  exact (show Even (q-1) by obtain ⟨k,hk⟩ := odd; exact ⟨k,by omega⟩).neg_one_pow

theorem scalar {q : ℕ} (lt : q<p) (tag : q=5 ∨ q=7)
    (h : VariableSlope.ScalarTests p q) : Cross p q := by
  intro a b c
  rcases tag with rfl|rfl
  · have b := bounds h (by decide) (by decide)
    apply five lt b.1 b.2
  have b := bounds h (by decide) (by decide)
  apply seven lt b.1 b.2

#print axioms bounds
#print axioms scalar
#print axioms five
#print axioms seven

end
end Proofs.Beal.VariableOrbitOddMomentPrimes
