module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # Cyclic differences of rational frequencies in a dyadic denominator interval -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeFrequencies
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
abbrev Index := ℕ × ℕ

def family (S : Finset ℕ) : Finset Index :=
  S.biUnion fun p => (Ico 1 p).image fun a => (p,a)

structure Band (X : ℕ) (S : Finset ℕ) : Prop where
  prime : ∀ p ∈ S, p.Prime
  low : ∀ p ∈ S, X<p
  high : ∀ p ∈ S, p≤2*X

variable {X : ℕ} {S : Finset ℕ} {i j k : Index}

theorem mem : i ∈ family S ↔ i.1 ∈ S ∧ 0 < i.2 ∧ i.2 < i.1 := by
  rcases i with ⟨p,a⟩
  simp [family, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

def gap (i j : Index) : ℕ :=
  if j.2*i.1 ≤ i.2*j.1 then i.2*j.1 - j.2*i.1
    else i.2*j.1 + i.1*j.1 - j.2*i.1

theorem relation (hi : i ∈ family S) (hj : j ∈ family S) :
    gap i j + j.2*i.1 = i.2*j.1 ∨
    gap i j + j.2*i.1 = i.2*j.1 + i.1*j.1 := by
  have a := mem.mp hi
  have b := mem.mp hj
  have h := Nat.mul_lt_mul_of_pos_right b.2.2 (a.2.1.trans a.2.2)
  rw [mul_comm j.1 i.1] at h
  unfold gap
  split <;> omega

theorem cast (hi : i ∈ family S) (hj : j ∈ family S) :
    (gap i j : ZMod i.1) = i.2 * (j.1 : ZMod i.1) ∧
    (gap i j : ZMod j.1) = -(j.2 * (i.1 : ZMod j.1)) := by
  constructor
  · rcases relation hi hj with h|h <;>
      simpa using congrArg (Nat.cast : ℕ → ZMod i.1) h
  · apply eq_neg_of_add_eq_zero_left
    rcases relation hi hj with h|h <;>
      simpa using congrArg (Nat.cast : ℕ → ZMod j.1) h

private theorem recover (b : Band X S) (hi : i ∈ family S) (hj : j ∈ family S)
    (hk : k ∈ family S) (e : (i.2:ZMod i.1)*j.1 = (i.2:ZMod i.1)*k.1) :
    j.1=k.1 := by
  obtain ⟨ip,ia,ai⟩ := mem.mp hi
  have jp := (mem.mp hj).1
  have kp := (mem.mp hk).1
  let _ : Fact i.1.Prime := ⟨b.prime _ ip⟩
  have nz : (i.2:ZMod i.1)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ia ai
  have e' : ((j.1-X:ℕ):ZMod i.1) = ((k.1-X:ℕ):ZMod i.1) := by
    rw [Nat.cast_sub (b.low _ jp).le,Nat.cast_sub (b.low _ kp).le,mul_left_cancel₀ nz e]
  have h := congrArg ZMod.val e'
  have := b.low _ ip
  have := b.low _ jp
  have := b.low _ kp
  have := b.high _ jp
  have := b.high _ kp
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at h
  omega

theorem inj (b : Band X S) (hi : i ∈ family S) :
    Set.InjOn (gap i) ↑(family S) := by
  rintro ⟨r,a⟩ hj ⟨s,c⟩ hk e
  have h : r=s := recover b hi hj hk (by rw [← (cast hi hj).1,← (cast hi hk).1,e])
  subst s
  have l : a<r := (mem.mp hj).2.2
  have m : c<r := (mem.mp hk).2.2
  have z : r*i.1 = i.1*r := Nat.mul_comm ..
  have t : 0 < i.1 := (mem.mp hi).2.1.trans (mem.mp hi).2.2
  have := Nat.mul_lt_mul_of_pos_right l t
  have := Nat.mul_lt_mul_of_pos_right m t
  have u := relation hi hj
  have v := relation hi hk
  simp only at u v
  have eq : a*i.1 = c*i.1 := by omega
  rw [Nat.eq_of_mul_eq_mul_right t eq]

theorem pos (b : Band X S) (hi : i ∈ family S) (hj : j ∈ family S) (ne : j≠i) :
    0<gap i j := by
  apply Nat.pos_of_ne_zero
  intro h
  apply ne
  apply inj b hi hj hi
  rw [h]
  simp [gap]

theorem add (b : Band X S) (hi : i ∈ family S) (hj : j ∈ family S) (ne : j≠i) :
    gap i j + gap j i = i.1*j.1 := by
  have h := pos b hi hj ne
  have a := mem.mp hi
  have c := mem.mp hj
  have u := Nat.mul_lt_mul_of_pos_right a.2.2 (c.2.1.trans c.2.2)
  have v := Nat.mul_lt_mul_of_pos_right c.2.2 (a.2.1.trans a.2.2)
  rw [mul_comm j.1 i.1] at v
  unfold gap at h ⊢
  rw [mul_comm j.1 i.1]
  split_ifs at * <;> omega

theorem rev_inj (b : Band X S) (hi : i ∈ family S) :
    Set.InjOn (fun j => gap j i) ↑((family S).erase i) := by
  intro j hj k hk e
  obtain ⟨j',hj'⟩ := mem_erase.mp hj
  obtain ⟨k',hk'⟩ := mem_erase.mp hk
  change gap j i = gap k i at e
  have eq := recover b hi hj' hk' (by
    apply neg_injective
    rw [← (cast hj' hi).2,← (cast hk' hi).2,e])
  have a := add b hi hj' j'
  have c := add b hi hk' k'
  rw [eq,e,← c] at a
  exact inj b hi hj' hk' (Nat.add_right_cancel a)

#print axioms inj
#print axioms rev_inj
#print axioms add

end
end Proofs.Beal.VariableOrbitBridgeFrequencies
