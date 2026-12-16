module

public import Proofs.Beal.VariableOrbitOddMomentPower
import Mathlib.Tactic

/-! # Moving a digit by a fixed permutation of the labels -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentLabel
open Finset VariableOrbitOddMoment VariableOrbitOddMomentPower
noncomputable section
set_option maxHeartbeats 800000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {R : Type*} [Field R] [Algebra (ZMod q) R]
local notation "ι" => algebraMap (ZMod q) R

def idx (a : (ZMod p)ˣ) (n : ℕ) : ℕ := ((a:ZMod p)*n).val

def move (a : (ZMod p)ˣ) (F : ℕ → ZMod q) (n : ℕ) : ZMod q := F (idx a⁻¹ n)

theorem inside (a : (ZMod p)ˣ) {i : ℕ} (hi : i ∈ Ico 1 p) :
    idx a i ∈ Ico 1 p := by
  let u := ZMod.unitOfCoprime i (co hi)
  exact mem_Ico.mpr ⟨ZMod.val_pos.mpr (Units.ne_zero (a*u)),ZMod.val_lt _⟩

theorem back (a : (ZMod p)ˣ) {i : ℕ} (hi : i ∈ Ico 1 p) :
    idx a⁻¹ (idx a i)=i := by
  rw [idx,idx,ZMod.natCast_zmod_val,←mul_assoc,←Units.val_mul,
    inv_mul_cancel,Units.val_one,one_mul,ZMod.val_natCast_of_lt (mem_Ico.mp hi).2]

theorem permute (a : (ZMod p)ˣ) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ n ∈ Ico 1 p, f n = ∑ n ∈ Ico 1 p, f (idx a n) := by
  symm
  apply sum_bij' (fun i _ => idx a i) (fun i _ => idx a⁻¹ i)
  · exact fun _ hi => inside a hi
  · exact fun _ hi => inside a⁻¹ hi
  · exact fun _ hi => back a hi
  · exact fun _ hi => by simpa only [inv_inv] using back a⁻¹ hi
  · exact fun _ _ => rfl

theorem poly_move (a : (ZMod p)ˣ) (F : ℕ → ZMod q) {w : R} (hw : IsPrimitiveRoot w p) :
    poly p (move a F) w = poly p F (w^(a:ZMod p).val) := by
  rw [poly,poly,permute a]
  apply sum_congr rfl
  intro n hn
  rw [move,back a hn,times hw]
  rfl

theorem test {a : (ZMod p)ˣ} {F : ℕ → ZMod q} (h : Test p (move a F)) : Test p F := by
  intro k hk
  let u := ZMod.unitOfCoprime k hk
  let b := u*a⁻¹
  have hb : (b:ZMod p).val.Coprime p :=
    co (mem_Ico.mpr ⟨ZMod.val_pos.mpr b.ne_zero,ZMod.val_lt _⟩)
  refine Eq.trans ?_ (h _ hb)
  rw [moment,moment,permute a (fun n => (↑((b:ZMod p).val*n%p):ZMod q) * move a F n)]
  apply sum_congr rfl
  intro i hi
  have e : (b:ZMod p).val*idx a i%p=k*i%p := by
    rw [←ZMod.val_natCast,←ZMod.val_natCast,Nat.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val,
      idx,ZMod.natCast_zmod_val,←mul_assoc,←Units.val_mul]
    simp [b,u]
  rw [move,e,back a hi]

theorem linear {w : R} (hw : IsPrimitiveRoot w p) :
    (∑ i ∈ Ico 1 p, (i:R)*w^i)*(w-1)=p := by
  have e (i : ℕ) :
      (i:R)*w^i*(w-1) = ((↑(i+1:ℕ):R)*w^(i+1) - (i:R)*w^i) - w*w^i := by
    rw [Nat.cast_succ,pow_succ]
    ring
  have t : ∑ i ∈ range p, (i:R)*w^i = ∑ i ∈ Ico 1 p, (i:R)*w^i := by
    rw [show range p=Ico 0 p from by ext; simp,←sum_Ico_consecutive _ (by decide : 0≤1)
      hp.out.one_lt.le]
    simp
  rw [←t,sum_mul]
  simp_rw [e]
  have b := sum_range_sub (fun i => (i:R)*w^i) p
  rw [sum_sub_distrib,b,←mul_sum,hw.geom_sum_eq_zero hp.out.one_lt,hw.pow_eq_one]
  simp

theorem constant {w : R} (hw : IsPrimitiveRoot w p) :
    ∑ i ∈ Ico 1 p, w^i = -1 := by
  have h := hw.geom_sum_eq_zero hp.out.one_lt
  rw [show range p=Ico 0 p from by ext; simp,←sum_Ico_consecutive _ (by decide : 0≤1)
      hp.out.one_lt.le] at h
  simpa using eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

#print axioms poly_move
#print axioms test
#print axioms linear
#print axioms constant

end
end Proofs.Beal.VariableOrbitOddMomentLabel
