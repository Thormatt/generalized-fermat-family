module

public import Proofs.Beal.VariableOrbitCMDiscriminant
import Mathlib.Tactic

/-! # Relative discriminant as a product of conductors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMConductors
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open NumberField

open VariableAwayFields (Range)
open VariableOrbitRankSubfield (F)
open VariableOrbitRankCriterion (D)

private theorem combine {p q a b m e f d : ℕ}
    (pos : 0<q) (am : a ≤ m) (bm : b ≤ m)
    (top : e = p^(4*m - 2*b)*q^(4*m - 2*a))
    (up : e = q^(2*a)*f^2) (down : f = p^b*d^2) :
    f = d*p^m*q^(m-a) := by
  have aux : f*p^b = (p^m*q^(m-a))^2 := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    apply Nat.mul_left_cancel (pow_pos pos (2*a))
    change q^(2*a)*(f*p^b)^2 = q^(2*a)*((p^m*q^(m-a))^2)^2
    calc
      _ = e * p^(2*b) := by rw [up,mul_comm 2 b,pow_mul]; ring
      _ = p^((4*m - 2*b)+2*b)*q^(4*m - 2*a) := by rw [top,pow_add]; ring
      _ = p^(m*(2*2))*q^(2*a + (m-a)*(2*2)) := by
        rw [show 4*m - 2*b + 2*b=m*(2*2) by omega,show 4*m - 2*a=2*a + (m-a)*(2*2) by omega]
      _ = _ := by rw [pow_add,pow_mul p,pow_mul q (m-a)]; ring
  apply Nat.pow_left_injective (by decide : 2 ≠ 0)
  change f^2=(d*p^m*q^(m-a))^2
  calc
    f^2 = (f*p^b)*d^2 := by rw [down]; ring
    _ = _ := by rw [aux]; ring

/-- For the fixed field of inversion on the qth roots, the ratio of its
absolute discriminant to that of its real subfield is the product of
the conductors of the characters odd at p and even at q. -/
theorem ratio {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q) [ho : Fact (Odd q)] :
    (discr (F E h)).natAbs = (discr (D E h)).natAbs * p^((p-1)*(q-1)/4) *
      q^((p-1)*(q-1)/4 - (p-1)/2) := by
  let a := (p-1)/2
  let b := (q-1)/2
  let m := (p-1)*(q-1)/4
  have ea : p-1 = 2*a := by
    have op := hp.out.odd_of_ne_two h.odd.ne'
    obtain ⟨k,hk⟩ := op
    unfold a
    omega
  have eb : q-1 = 2*b := by
    obtain ⟨k,hk⟩ := ho.out
    unfold b
    omega
  have ef : (p-1)*(q-1) = 4*(a*b) := by rw [ea,eb]; ring
  have em : m=a*b := by unfold m; rw [ef,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  have aa : 0<a := by have := h.odd; omega
  have bb : 0<b := by have := hq.out.two_le; omega
  have am : a ≤ m := by rw [em]; exact Nat.le_mul_of_pos_right _ bb
  have bm : b ≤ m := by rw [em]; exact Nat.le_mul_of_pos_left _ aa
  have high := VariableOrbitCMDiscriminant.full E h
  rw [ef,←em,ea,eb] at high
  have middle := VariableOrbitCMDiscriminant.upper E h
  rw [ea] at middle
  exact combine hq.out.pos am bm high middle (VariableOrbitCMDiscriminant.lower E h)

#print axioms ratio

end
end Proofs.Beal.VariableOrbitCMConductors
