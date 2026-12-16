module

public import Proofs.Beal.VariableOrbitMassResidues
import Mathlib.Tactic

/-! # Counting lifts of residue classes in an interval -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassInterval
noncomputable section
open Finset

/-- Record the quotient after subtracting the left endpoint and the original residue. -/
theorem lifts {n A X : ℕ} [NeZero n] (S : Finset ℕ) (T : Finset (ZMod n))
    (rangeS : ∀ q ∈ S, A < q ∧ q ≤ A+X) (sub : ∀ q ∈ S, (q : ZMod n) ∈ T) :
    S.card ≤ (X/n+1)*T.card := by
  rw [← card_range (X/n+1),← card_product]
  refine card_le_card_of_injOn (fun q => ((q-A)/n,(q:ZMod n))) ?_ ?_
  · intro q hq
    have r := rangeS q hq
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (show q-A ≤ X by omega))),sub q hq⟩
  intro a ha b hb eq
  have h1 : (a-A)/n = (b-A)/n := congrArg Prod.fst eq
  have h2 : (a:ZMod n) = b := congrArg Prod.snd eq
  have la := (rangeS a ha).1
  have lb := (rangeS b hb).1
  have h3 : ((a-A:ℕ) : ZMod n) = ((b-A:ℕ) : ZMod n) := by
    rw [Nat.cast_sub la.le,Nat.cast_sub lb.le,h2]
  have h4 := congrArg ZMod.val h3
  rw [ZMod.val_natCast,ZMod.val_natCast] at h4
  have h5 := Nat.mod_add_div (a-A) n
  rw [h4,h1,Nat.mod_add_div] at h5
  omega

theorem bound {n A X : ℕ} [NeZero n] (S : Finset ℕ) (T : Finset (ZMod n))
    (rangeS : ∀ q ∈ S, A < q ∧ q ≤ A+X) (sub : ∀ q ∈ S, (q : ZMod n) ∈ T) :
    S.card*n ≤ (X+n)*T.card := by
  calc
    _ ≤ (X/n+1)*T.card*n := Nat.mul_le_mul_right _ (lifts S T rangeS sub)
    _ = (X/n*n+n)*T.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

#print axioms lifts
#print axioms bound

end
end Proofs.Beal.VariableOrbitMassInterval
