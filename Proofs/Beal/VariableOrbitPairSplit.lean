module

public import Proofs.Beal.VariableOrbitPairRatio
import Mathlib.Tactic

/-! # Lifting an even progression one binary digit at a time -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairSplit

open VariableOrbitPairRatio (cop)
set_option maxHeartbeats 1000000

private theorem residues {D x s : ℕ} (pos : 0<D) (h : x ≡ s [MOD D]) :
    x % (2*D) = s%D ∨ x % (2*D) = s%D + D := by
  have lt := Nat.mod_lt x (by omega : 0<2*D)
  have r : (x % (2*D))%D = s%D := (Nat.mod_mod_of_dvd _ (dvd_mul_left D 2)).trans h
  rcases lt_or_ge (x % (2*D)) D with l|l
  · exact Or.inl ((Nat.mod_eq_of_lt l).symm.trans r)
  rw [Nat.mod_eq_sub_mod l,Nat.mod_eq_of_lt (by omega : x%(2*D)-D<D)] at r
  exact Or.inr (by rw [←r,Nat.sub_add_cancel l])

theorem cover {D x s t u : ℕ} (pos : 0<D) (ts : t ≡ s [MOD D]) (us : u ≡ s [MOD D])
    (ne : ¬t ≡ u [MOD 2*D]) : x ≡ s [MOD D] ↔ x ≡ t [MOD 2*D] ∨ x ≡ u [MOD 2*D] := by
  constructor
  · intro h
    have a := residues pos h
    have b := residues pos ts
    have c := residues pos us
    unfold Nat.ModEq at ne ⊢
    grind
  rintro (h|h)
  · exact (h.of_mul_left 2).trans ts
  exact (h.of_mul_left 2).trans us

theorem different {M a t u : ℕ} (dv : 2^a ∣ M)
    (et : t ≡ 1+2^a [MOD 2^(a+1)]) (eu : u ≡ 1 [MOD 2^(a+1)]) :
    ¬t ≡ u [MOD 2*M] := by
  intro h
  have ext : 2^(a+1) ∣ 2*M := by rw [pow_succ']; exact Nat.mul_dvd_mul_left _ dv
  have e := et.symm.trans ((h.of_dvd ext).trans eu)
  exact Nat.not_dvd_of_pos_of_lt (by positivity)
    (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)) (Nat.add_modEq_left_iff.mp e)

theorem lifts {M s a : ℕ} [NeZero M] (co : s.Coprime M) (pos : 0<a) (dv : 2^a∣M)
    (nd : ¬2^(a+1)∣M) (cls : s ≡ 1 [MOD 2^a]) :
    ∃ t u : ℕ, t ≡ s [MOD M] ∧ u ≡ s [MOD M] ∧ t.Coprime (2*M) ∧ u.Coprime (2*M) ∧
      t ≡ 1+2^a [MOD 2^(a+1)] ∧ u ≡ 1 [MOD 2^(a+1)] := by
  have even := (dvd_pow_self 2 pos.ne').trans dv
  have step : s+M ≡ s [MOD M] := Nat.add_modEq_left_iff.mpr (dvd_refl _)
  have cs := cop co even (Nat.ModEq.refl s)
  have ct := cop co even step
  have branch {x : ℕ} (h : x ≡ 1 [MOD 2^a]) :
      x ≡ 1+2^a [MOD 2^(a+1)] ∨ x ≡ 1 [MOD 2^(a+1)] := by
    rw [pow_succ']
    apply (cover (by positivity : 0<2^a)
      (Nat.add_modEq_left_iff.mpr (dvd_refl (2^a))) (Nat.ModEq.refl 1) ?_).mp h
    rw [Nat.add_modEq_left_iff]
    exact Nat.not_dvd_of_pos_of_lt (by positivity) (by rw [two_mul]; exact Nat.lt_add_of_pos_right (by positivity))
  have distinct : ¬s+M ≡ s [MOD 2^(a+1)] := fun e => nd (Nat.add_modEq_left_iff.mp e)
  rcases branch cls with l|l <;> rcases branch ((step.of_dvd dv).trans cls) with r|r
  · exact (distinct (r.trans l.symm)).elim
  · exact ⟨s,s+M,Nat.ModEq.refl _,step,cs,ct,l,r⟩
  · exact ⟨s+M,s,step,Nat.ModEq.refl _,ct,cs,r,l⟩
  exact (distinct (r.trans l.symm)).elim

#print axioms cover
#print axioms different
#print axioms lifts

end Proofs.Beal.VariableOrbitPairSplit
