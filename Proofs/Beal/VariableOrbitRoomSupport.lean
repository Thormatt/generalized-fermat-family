module

public import Proofs.Beal.VariableOrbitRoomLookup
public import Proofs.Beal.VariableOrbitRoomNull
import Mathlib.Tactic

/-! # Jacobi support and disjointness at every unit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSupport
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRoomNull (lower)
open VariableOrbitRoomLog (hist)
open VariableOrbitJacobi (J)
variable {N ℓ : ℕ} [NeZero N] [large : Fact (1<N)] [hl : Fact ℓ.Prime]
    {r : ZMod ℓ} (hr : IsPrimitiveRoot r N) (k : (ZMod N)ˣ)

omit large in
theorem lift (a : ZMod N) (ha : a.val.Coprime N) : IsUnit a := by
  simpa using (ZMod.isUnit_iff_coprime _ _).mpr ha

theorem lookup (a : ZMod N) (ha : a.val.Coprime N) :
    J (hist hr k) (r^a.val) = 0 ↔ lower k a = true := by
  obtain ⟨i,rfl⟩ := lift a ha
  simp only [lower,decide_eq_true_eq]
  exact VariableOrbitRoomLookup.lookup hr i k

theorem opposite (a : ZMod N) (ha : a.val.Coprime N) :
    (-a).val.Coprime N ∧ (lower k a = true → ¬lower k (-a) = true) := by
  obtain ⟨i,rfl⟩ := lift a ha
  refine ⟨ZMod.val_coe_unit_coprime (-i),?_⟩
  have ni : NeZero (i:ZMod N) := ⟨i.ne_zero⟩
  have nk : NeZero ((k:ZMod N)*(i:ZMod N)) := ⟨(k*i).ne_zero⟩
  simp only [lower,decide_eq_true_eq,mul_neg,ZMod.val_neg_of_ne_zero]
  omega

omit large in
include hr in
theorem tame : (N:ZMod ℓ) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff N ℓ).not.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos N)
    (lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hl.out.one_lt)
      (VariableOrbitCompositeCharacter.divides hr)) (Nat.sub_lt hl.out.pos (by decide))))

#print axioms lookup
#print axioms opposite
#print axioms tame

end
end Proofs.Beal.VariableOrbitRoomSupport
