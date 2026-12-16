module

public import Proofs.Beal.VariableOrbitRoomCubicOrient
import Mathlib.Tactic

/-! # Primitive and distinct infinity coordinates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicDistinct
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitRoomCubicOrient
open VariableOrbitRankInfinityDistinct (Labels distinct)
open VariableOrbitRankProduct (δ)

variable {F : Type*} [Field F] {p : ℕ} {w : F}

theorem abs_delta (w : F) (a : ℤ) : δ (w^a) = δ (w^a.natAbs) := by
  cases a with
  | ofNat n => simp
  | negSucc n => simp [δ,zpow_negSucc,mul_comm]

private def short (a : ℤ) : Prop := 0<a.natAbs ∧ a.natAbs ≤ 11
private instance (a : ℤ) : Decidable (short a) := by unfold short; infer_instance

private theorem values : ∀ i e, short (x i e) ∧ short (j i e) ∧
    short (k i e) ∧ short (l i e) ∧
    (j i e).natAbs ≠ (x i e).natAbs ∧ (k i e).natAbs ≠ (x i e).natAbs ∧
    (l i e).natAbs ≠ (x i e).natAbs ∧ (j i e).natAbs ≠ (k i e).natAbs ∧
    (j i e).natAbs ≠ (l i e).natAbs ∧ (l i e).natAbs ≠ (k i e).natAbs := by
  decide +kernel

variable [hp : Fact p.Prime]

theorem labels (hw : IsPrimitiveRoot w p) (big : 32<p) (i : Fin 8) (e : Fin 4) :
    Labels p (X i e w) (J i e w) (K i e w) (L i e w) := by
  have prim {a : ℤ} (ha : short a) : IsPrimitiveRoot (w^a) p := by
    have h := hw.pow_of_coprime a.natAbs (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt ha.1 (lt_of_le_of_lt ha.2 (by omega)))).symm
    cases a with
    | ofNat n => simpa using h
    | negSucc n => simpa [zpow_negSucc] using h.inv
  have sep {a b : ℤ} (ha : short a) (hb : short b) (ab : a.natAbs ≠ b.natAbs) :
      δ (w^a) ≠ δ (w^b) := by
    rw [abs_delta,abs_delta]
    exact distinct hw ab (lt_of_le_of_lt (Nat.add_le_add ha.2 hb.2) (by omega))
  obtain ⟨a,b,c,d,ba,ca,da,bc,bd,dc⟩ := values i e
  exact ⟨prim a,prim b,prim c,prim d,sep b a ba,sep c a ca,sep d a da,
    sep b c bc,sep b d bd,sep d c dc⟩

#print axioms abs_delta
#print axioms labels

end
end Proofs.Beal.VariableOrbitRoomCubicDistinct
