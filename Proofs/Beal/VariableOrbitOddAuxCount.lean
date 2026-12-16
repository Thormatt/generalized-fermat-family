module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-! # Small exceptional sets measured against all reduced residue classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddAuxCount
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
variable {M K B p : ℕ} {P Q : ℕ → Prop}

/-- Outside the small primes, the property fits inside arbitrarily few classes
relative to the number of units. M can be chosen coprime to any fixed B. -/
def Rare (P : ℕ → Prop) : Prop :=
  ∀ B : ℕ, 0<B → ∀ ε : ℝ, 0<ε → ∃ M : ℕ, 0<M ∧ B.Coprime M ∧
  ∃ S : Finset (ZMod M), (S.card:ℝ) < ε * (M.totient:ℝ) ∧
    ∀ p : ℕ, p.Prime → M<p → P p → (p:ZMod M) ∈ S

def join (cp : M.Coprime K) (A : Finset (ZMod M)) (D : Finset (ZMod K)) :
    Finset (ZMod (M*K)) :=
  (A ×ˢ D).map (ZMod.chineseRemainder cp).symm.toEquiv.toEmbedding

theorem card (cp : M.Coprime K) (A : Finset (ZMod M)) (D : Finset (ZMod K)) :
    (join cp A D).card=A.card*D.card := by simp [join]

theorem mem (cp : M.Coprime K) {A : Finset (ZMod M)} {D : Finset (ZMod K)}
    (a : (p:ZMod M) ∈ A) (b : (p:ZMod K) ∈ D) : (p:ZMod (M*K)) ∈ join cp A D := by
  refine mem_map.mpr ⟨((p:ZMod M),(p:ZMod K)),mem_product.mpr ⟨a,b⟩,?_⟩
  apply (ZMod.chineseRemainder cp).injective
  change (ZMod.chineseRemainder cp) ((ZMod.chineseRemainder cp).symm _) = _
  rw [RingEquiv.apply_symm_apply,map_natCast]
  rfl

def reduced (M : ℕ) [NeZero M] : Finset (ZMod M) :=
  univ.map ⟨fun u : (ZMod M)ˣ => u,Units.val_injective⟩

theorem count (M : ℕ) [NeZero M] : (reduced M).card=M.totient := by
  rw [reduced,card_map,card_univ,ZMod.card_units_eq_totient]

theorem prime [NeZero M] (pr : p.Prime) (lt : M<p) : (p:ZMod M) ∈ reduced M := by
  have h := (ZMod.isUnit_iff_coprime _ _).mpr (pr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos M) lt))
  exact mem_map.mpr ⟨h.unit,mem_univ _,h.unit_spec⟩

theorem mono (h : Rare P) (f : ∀ p : ℕ, p.Prime → Q p → P p) : Rare Q := by
  intro B pos ε e
  obtain ⟨M,m,c,S,s,t⟩ := h B pos ε e
  exact ⟨M,m,c,S,s,fun p pr gt u => t p pr gt (f p pr u)⟩

theorem union (a : Rare P) (b : Rare Q) : Rare (fun p => P p ∨ Q p) := by
  intro B pos ε e
  obtain ⟨M,m,c,A,s,t⟩ := a B pos (ε/2) (by positivity)
  obtain ⟨K,k,d,D,u,v⟩ := b (B*M) (Nat.mul_pos pos m) (ε/2) (by positivity)
  let _ : NeZero M := ⟨m.ne'⟩
  let _ : NeZero K := ⟨k.ne'⟩
  have cp := Nat.Coprime.of_dvd_left (dvd_mul_left M B) d
  have kb := Nat.Coprime.of_dvd_left (dvd_mul_right B M) d
  refine ⟨M*K,Nat.mul_pos m k,c.mul_right kb,
    join cp A (reduced K) ∪ join cp (reduced M) D,?_,?_⟩
  · refine lt_of_le_of_lt (Nat.cast_le.mpr (card_union_le _ _)) ?_
    rw [card,card,count,count,Nat.totient_mul cp]
    push_cast
    have mp : 0 < (M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr m
    have kp : 0 < (K.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr k
    linarith [mul_lt_mul_of_pos_right s kp,mul_lt_mul_of_pos_left u mp]
  intro p pr gt h
  have ml := lt_of_le_of_lt (Nat.le_mul_of_pos_right M k) gt
  have kl := lt_of_le_of_lt (Nat.le_mul_of_pos_left K m) gt
  exact mem_union.mpr (h.imp (fun y => mem cp (t p pr ml y) (prime pr kl))
    (fun y => mem cp (prime pr ml) (v p pr kl y)))

theorem none : Rare (fun _ => False) := by
  intro B _ ε e
  exact ⟨1,by decide,Nat.coprime_one_right _,∅,by simpa using e,by simp⟩

theorem finite {ι : Type} [Fintype ι] {R : ι → ℕ → Prop}
    (h : ∀ i, Rare (R i)) : Rare (fun p => ∃ i, R i p) := by
  suffices g : ∀ S : Finset ι, Rare (fun p => ∃ i ∈ S, R i p) by
    simpa using g univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using none
  | @insert x S _ ih =>
    simpa only [exists_mem_insert] using union (h x) ih

#print axioms union
#print axioms finite

end
end Proofs.Beal.VariableOrbitOddAuxCount
