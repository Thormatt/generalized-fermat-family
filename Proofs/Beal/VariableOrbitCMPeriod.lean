module

public import Proofs.Beal.VariableOrbitCMIdealCount
import Mathlib.Tactic

/-! # Residue degree from any Frobenius lift modulo inertia -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMPeriod
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField Ideal VariableOrbitCMIdealCount
open scoped Classical

theorem finite_period (L : Type) [Field L] [Fintype L] (p f k : ℕ)
    (hp : 1 < p) (card : Fintype.card L = p^f) :
    (∀ x : L, x^(p^k) = x) ↔ f ∣ k := by
  have pos : 0 < p^k := pow_pos (by omega) _
  rw [← Nat.pow_sub_one_dvd_pow_sub_one_iff hp,← card,
    ← FiniteField.forall_pow_eq_one_iff]
  have aux (x : Lˣ) : (x:L)^(p^k) = (x:L) ↔ x^(p^k-1) = 1 := by
    rw [← Units.val_pow_eq_pow_val,← Units.ext_iff (u:=x^(p^k)) (v:=x),
      ← mul_left_inj x (b:=x^(p^k-1)) (c:=1),← pow_succ, Nat.sub_add_cancel pos,one_mul]
  exact ⟨fun h x => (aux x).mp (h x), fun h x => by
    by_cases hx : x = 0
    · rw [hx, zero_pow pos.ne']
    exact (aux (Units.mk0 x hx)).mpr (h _)⟩

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : ℕ) [hp : Fact p.Prime] (P : Ideal (𝓞 K))
    [hP : P.IsMaximal] [hov : P.LiesOver (span {(p:ℤ)})]

attribute [local instance] Ideal.Quotient.field

theorem period (σ : Gal(K/ℚ)) (frob : ∀ x : 𝓞 K, σ • x - x^p ∈ P) (k : ℕ) :
    σ^k ∈ P.inertia Gal(K/ℚ) ↔ degree K p ∣ k := by
  let L := (𝓞 K) ⧸ P
  let _ : Fintype L := Fintype.ofFinite _
  have card : Fintype.card L = p^degree K p := by
    rw [← Nat.card_eq_fintype_card]
    rw [←prime_norm K p ⟨P,inferInstance,inferInstance⟩,Ideal.absNorm_apply,
      Submodule.cardQuot_apply]
  have power (x : 𝓞 K) : Ideal.Quotient.mk P ((σ^k) • x) =
      (Ideal.Quotient.mk P x)^(p^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, Ideal.Quotient.eq.mpr (frob _), map_pow, ih,
        pow_succ p, pow_mul]
  rw [Ideal.mem_inertia, ←finite_period L p _ k hp.out.one_lt card]
  simp_rw [←Ideal.Quotient.eq,power]
  constructor
  · intro h x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I:=P) x
    exact h a
  exact fun h x => h _

#print axioms finite_period
#print axioms period

end
end Proofs.Beal.VariableOrbitCMPeriod
