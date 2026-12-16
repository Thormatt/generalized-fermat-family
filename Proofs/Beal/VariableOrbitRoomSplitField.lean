module

public import Proofs.Beal.VariableWitt
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic

/-! # An explicit common unramified splitting ring for all characters -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSplitField
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableWitt
variable (q N : ℕ) [hq : Fact q.Prime] [NeZero N]

abbrev F := GaloisField q N.totient.totient
abbrev O := W q (F q N)

omit hq in
theorem positive : 0<N.totient.totient :=
  Nat.totient_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))

instance finite : Finite (F q N) := by
  let _ : NeZero N.totient.totient := ⟨(positive N).ne'⟩
  infer_instance

theorem enough (good : ¬q ∣ N.totient) :
    HasEnoughRootsOfUnity (O q N) (Monoid.exponent (ZMod N)ˣ) := by
  have dv : Monoid.exponent (ZMod N)ˣ ∣ Nat.card (F q N)ˣ := by
    rw [Nat.card_units,GaloisField.card _ _ (positive N).ne']
    refine Group.exponent_dvd_card.trans ?_
    rw [ZMod.card_units_eq_totient]
    exact (Nat.ModEq.pow_totient (hq.out.coprime_iff_not_dvd.mpr good)).symm.dvd'
  let _ : NeZero (Nat.card (F q N)ˣ) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(F q N)ˣ)
  have r : IsPrimitiveRoot (x : F q N) (Nat.card (F q N)ˣ) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hx)
  let _ : HasEnoughRootsOfUnity (O q N) (Nat.card (F q N)ˣ) :=
    ⟨⟨_,liftRoot_primitive q r⟩,inferInstance⟩
  exact HasEnoughRootsOfUnity.of_dvd (O q N) dv

#print axioms enough

end
end Proofs.Beal.VariableOrbitRoomSplitField
