module

public import Proofs.Beal.VariableOrbitGeneralEven
public import Proofs.Beal.VariableOrbitGeneralVariation
public import Proofs.Beal.VariableOrbitGeneralDiagonal
public import Proofs.Beal.VariableOrbitUniversalProduct
import Mathlib.Tactic

/-! # Exact full-order determinant criterion without the reciprocal residue assumption -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGeneralSafe
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitUniversalAlgebra
open VariableOrbitProgressionConvolution (M two_ne)
open VariableOrbitSafeParity (signed)
open VariableOrbitProgressionFamily (Linear)
open VariableOrbitProgressionDeterminant (D)
variable {p q r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (ord : orderOf (q:ZMod r)=r-1)
    (large : q<p) (odd : Odd q)

include safe ord odd in
omit hp in
theorem cls : (p:ZMod q)≠1 := by
  have neq : r≠q := by
    intro e
    have z : (q:ZMod r)=0 := by rw [←e,ZMod.natCast_self]
    rw [z,orderOf_zero] at ord
    have := hr.out.one_lt
    omega
  have h := mul_ne_zero (two_ne odd) (VariableOrbitUniversalCut.prime_ne neq)
  rw [safe,Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one]
  exact fun e => h (add_eq_right.mp e)

include safe ro ord large odd

theorem real : C p q ∣ P p q :=
  VariableOrbitGeneralEven.criterion safe ro ord (cls safe ord odd) odd _ (z_C large.ne' odd)
    (VariableOrbitGeneralVariation.real large)

theorem base : A p q ∣ M p q ↔ signed r (A p q) ≠ 0 :=
  VariableOrbitSafeOdd.criterion safe ro ord odd _ (z_A (p:=p) (q:=q))
    (VariableOrbitGeneralVariation.base large odd (cls safe ord odd))

theorem mixed (t : ℕ) (lo : 1<t) (hi : t<q-1) (ev : Even t) :
    B p q t ∣ M p q ↔ signed r (B p q t) ≠ 0 :=
  VariableOrbitSafeOdd.criterion safe ro ord odd _
    (VariableOrbitGeneralParity.z_B large.ne' odd lo hi ev)
    (VariableOrbitGeneralVariation.mixed large odd t)

theorem criterion :
    Linear p q ↔ signed r (A p q) ≠ 0 ∧
      ∀ t : ℕ, 1<t → t<q-1 → Even t → signed r (B p q t) ≠ 0 := by
  rw [VariableOrbitUniversalProduct.linear large.ne' (by have := hq.out.two_le;omega) (cls safe ord odd) odd,base safe ro ord large odd,
    and_iff_right (real safe ro ord large odd)]
  apply and_congr_right'
  constructor
  · intro f t lo hi ev
    exact (mixed safe ro ord large odd t lo hi ev).mp
      (f t (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,ev⟩))
  · intro f t mem
    obtain ⟨range,ev⟩ := mem_filter.mp mem
    obtain ⟨lo,hi⟩ := mem_Ico.mp range
    exact (mixed safe ro ord large odd t lo hi ev).mpr (f t lo hi ev)

theorem determinant {g : ZMod q} (hg : IsPrimitiveRoot g (q-1)) :
    Linear p q ↔ ¬ (q:ℤ) ∣ D p odd g :=
  (criterion safe ro ord large odd).trans
    (VariableOrbitGeneralDiagonal.determinant large.ne' safe ro odd hg)

#print axioms cls
#print axioms criterion
#print axioms determinant

end
end Proofs.Beal.VariableOrbitGeneralSafe
