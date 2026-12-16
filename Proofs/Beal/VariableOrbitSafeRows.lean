module

public import Proofs.Beal.VariableOrbitSafeRow
public import Proofs.Beal.VariableOrbitProgressionProduct
public import Proofs.Beal.VariableOrbitProgressionParity
import Mathlib.Tactic

/-! # Reduction of all three types of row at index two -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeRows
open Finset VariableOrbitProgressionConvolution
open VariableOrbitSafeParity (signed)
open VariableOrbitProgressionFamily (Linear)
open VariableOrbitSafeHalf VariableOrbitSafeCorrelation
noncomputable section
set_option maxHeartbeats 1600000

variable {p q r u : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (ord : orderOf (q:ZMod r)=(r-1)/2)
    (large : q<p) (cls : (p:ZMod q)= -1) (odd : Odd q)

def Sums (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  signed r (A p q) ≠ 0 ∧ ∀ t : ℕ, 1<t → t<q-1 → Even t → signed r (B p q t) ≠ 0

include safe ro ord large cls odd

theorem criterion (uo : Odd u) (switch : (u:ZMod r)^((r-1)/2)= -1)
    (base : Varies u (A p q)) (real : Varies u (C p q))
    (mixed : ∀ t : ℕ, 1<t → t<q-1 → Even t → Varies u (B p q t)) :
    Linear p q ↔ Sums p q r := by
  have a := minus safe ro ord odd uo switch _ (z_A cls) base
  have c := plus safe ro ord cls odd uo switch _ (z_C large cls odd) real
  have b (t : ℕ) (lo : 1<t) (hi : t<q-1) (ev : Even t) :=
    minus safe ro ord odd uo switch _ (VariableOrbitProgressionParity.z_B p cls odd lo hi ev)
      (mixed t lo hi ev)
  rw [VariableOrbitProgressionProduct.linear large cls odd,a,and_iff_right c,Sums]
  apply and_congr_right'
  constructor
  · intro f t lo hi ev
    exact (b t lo hi ev).mp (f t (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,ev⟩))
  · intro f t mem
    obtain ⟨range,ev⟩ := mem_filter.mp mem
    obtain ⟨lo,hi⟩ := mem_Ico.mp range
    exact (b t lo hi ev).mpr (f t lo hi ev)

theorem variation (half : Odd ((r-1)/2))
    (base : ¬ Thin (auto (A p q))) (real : ¬ Thin (auto (C p q)))
    (mixed : ∀ t : ℕ, 1<t → t<q-1 → Even t → ¬ Thin (auto (B p q t))) :
    Linear p q ↔ Sums p q r := by
  obtain ⟨uo,switch⟩ := VariableOrbitSafeIndex.inverse half
  exact criterion safe ro ord large cls odd uo switch (inverse safe _ base)
    (inverse safe _ real) (fun t lo hi ev => inverse safe _ (mixed t lo hi ev))

#print axioms criterion
#print axioms variation

end
end Proofs.Beal.VariableOrbitSafeRows
