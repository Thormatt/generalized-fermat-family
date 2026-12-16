module

public import Proofs.Beal.VariableOrbitOddDeepProgression
import Mathlib.Tactic

/-! # Automatic visibility size for every member of the progression -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepSize
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitOddDeepDivisor (M)
open VariableOrbitOddDeepProgression (Offsets On factor)
variable {q p c C : ℕ} [hq : Fact q.Prime]

omit hq in
theorem large (hl : 3<q) : q^(q-2) ≤ M q := by
  let J := (range q).erase 1
  let f := fun j => 1+(q-1)*j
  have z : 0∈J := mem_erase.mpr ⟨by decide,mem_range.mpr (by omega)⟩
  have one : 1∈range q := mem_range.mpr (by omega)
  have bound := Finset.pow_card_le_prod (J.erase 0) f q (by
    intro j hj
    have n := (mem_erase.mp hj).1
    have s := Nat.mul_le_mul_left (q-1) (Nat.one_le_iff_ne_zero.mpr n)
    unfold f
    omega)
  rw [card_erase_of_mem z,show J.card=q-1 from by rw [show J=(range q).erase 1 from rfl,
    card_erase_of_mem one,card_range],Nat.sub_sub] at bound
  change q^(q-2) ≤ 2 * J.prod f
  rw [←mul_prod_erase J f z,show f 0=1 by simp [f],one_mul]
  exact bound.trans (Nat.le_mul_of_pos_left _ (by decide : 0<2))

omit hq in
theorem size (hl : 3<q) (pos : 0<C) (eq : p+1=q*((q-1)*M q*C)) :
    q^(q-2) ≤ p ∧ q<p := by
  have a := large hl
  have b : q < q^(q-2) := by
    simpa using (pow_lt_pow_right₀ (show 1<q by omega) (show 1<q-2 by omega))
  have u : M q ≤ (q-1)*M q*C := by
    have d := Nat.mul_le_mul_right (M q) (by omega : 1≤q-1)
    have w := Nat.mul_le_mul_left ((q-1)*M q) pos
    simpa using le_trans d (by simpa using w : (q-1)*M q ≤ (q-1)*M q*C)
  have t : M q < p+1 := by rw [eq]; nlinarith
  omega

theorem automatic (hl : 3<q) (off : Offsets q c) (e : On q c p) :
    q^(q-2) ≤ p ∧ q<p := by
  obtain ⟨_,pos,_,eq⟩ := factor hl off.1 off.2.1 e
  exact size hl pos eq

#print axioms automatic

end
end Proofs.Beal.VariableOrbitOddDeepSize
