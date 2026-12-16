module

public import Proofs.Beal.VariableOrbitOddDeepScalar
public import Proofs.Beal.VariableOrbitOddDeepDivisor
public import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-! # An explicit infinite prime progression preserving the divisor and scalar conditions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepProgression
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddDeepScalar (residue modulus)
open VariableOrbitOddDeepDivisor (M Divisors)
open VariableOrbitRayShiftScalar (fermat)
open VariableSlope (ScalarTests)
variable {q p c : ℕ} [hq : Fact q.Prime]

def On (q c p : ℕ) : Prop :=
  p ≡ residue q (M q) c [MOD modulus q (M q)]

def Offsets (q c : ℕ) : Prop :=
  0<c ∧ c%(q-1)=1 ∧ (residue q (M q) c).Coprime (modulus q (M q)) ∧
  ∀ (p : ℕ), p.Prime → q<p → On q c p →
    ScalarTests p q ∧ Odd (orderOf (q:ZMod p))

theorem positive (hl : 3<q) : 0<M q := by
  have h := VariableOrbitOddDeepDivisor.cop hl
  exact Nat.pos_of_ne_zero (by intro z;rw [z,Nat.coprime_zero_left] at h;omega)

theorem offsets (hl : 3<q) (nw : (fermat 2 q:ZMod q)≠0) : ∃ c, Offsets q c := by
  obtain ⟨c,pos,m,cp,g⟩ := VariableOrbitOddDeepScalar.choose hl
    (VariableOrbitOddDeepDivisor.cop hl) nw
  refine ⟨c,pos,m,cp,?_⟩
  intro p pr lt e
  obtain ⟨s,ord⟩ := g p pr lt e
  exact ⟨s,ord (VariableOrbitOddDeepDivisor.four hl)⟩

theorem factor (hl : 3<q) (hc : 0<c) (r : c%(q-1)=1) (e : On q c p) :
    ∃ C : ℕ, 0<C ∧ C%(q-1)=1 ∧ p+1=q*((q-1)*M q*C) := by
  let K := q*(q-1)*M q
  have g := positive hl
  have g' : 0<q-1 := by omega
  have kp : 0<K := Nat.mul_pos (Nat.mul_pos hq.out.pos g') g
  have u := Nat.ModEq.add_right 1 e
  have eq : residue q (M q) c+1=K*c := Nat.sub_add_cancel (Nat.mul_pos kp hc)
  have me : modulus q (M q)=K*(q*(q-1)) := by unfold K modulus;ring
  rw [me,eq] at u
  have div : K∣p+1 := (u.dvd_iff (dvd_mul_right K _)).mpr (dvd_mul_right K _)
  obtain ⟨C,ec⟩ := div
  rw [ec] at u
  have v := (Nat.ModEq.mul_left_cancel' kp.ne' u).of_dvd (dvd_mul_left (q-1) q)
  refine ⟨C,Nat.pos_of_ne_zero ?_,(show C%(q-1)=c%(q-1) from v).trans r,?_⟩
  · intro z
    rw [z,mul_zero] at ec
    omega
  rw [ec];unfold K;ring

theorem infinite (hl : 3<q) (off : Offsets q c) :
    Set.Infinite {p : ℕ | p.Prime ∧ q<p ∧ On q c p} := by
  have hm : modulus q (M q) ≠ 0 := by
    have := positive hl
    have : 0<q-1 := by omega
    unfold modulus
    positivity
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p,lt,pr,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (max N q) hm off.2.2.1
  exact ⟨p,⟨pr,by omega,eq⟩,by omega⟩

#print axioms offsets
#print axioms factor
#print axioms infinite

end
end Proofs.Beal.VariableOrbitOddDeepProgression
