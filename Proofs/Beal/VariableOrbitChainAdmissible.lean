module

public import Proofs.Beal.VariableOrbitChainCRT
public import Proofs.Beal.VariableOrbitChainMoment
public import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-! # Admissibility of three linear forms in one progression -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitChainAdmissible
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitChainSign (Avoid)
variable {q b ℓ : ℕ}

/-- Parameter n generates s, then r = 4s+1 and p = 8s+3. -/
def S (q b n : ℕ) := b/8 + 2*q^2*q.factorial*n
def R (q b n : ℕ) := 4*S q b n+1
def P (q b n : ℕ) := 8*S q b n+3
def M (q : ℕ) := 16*q^2*q.factorial

def Admissible (q b : ℕ) :=
  ∀ l : ℕ, l.Prime → ∃ n : ℕ, ¬ l∣S q b n ∧ ¬ l∣R q b n ∧ ¬ l∣P q b n

theorem equation (a : b%16=11) (q n : ℕ) : P q b n = b+M q*n := by
  have e : b=8*(b/8)+3 := by omega
  unfold P S M
  calc
    _ = 8*(b/8)+3+16*q^2*q.factorial*n := by ring
    _ = _ := by rw [←e]

theorem residues (a : b%16=11) (q n : ℕ) {m : ℕ} (d : m∣M q) :
    (P q b n:ZMod m)=(b:ZMod m) := by
  rw [equation a,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr d,
    zero_mul,add_zero]

theorem small (l : ℕ) (pr : l.Prime) (le : l≤q) : l∣M q :=
  dvd_mul_of_dvd_right (pr.dvd_factorial.mpr le) _

theorem big (gt : 7≤q) (l : ℕ) (pr : l.Prime) (lt : q<l) : ¬l∣M q := by
  have nt : ¬l∣2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have nq : ¬l∣q := Nat.not_dvd_of_pos_of_lt (by omega) lt
  rw [M,pr.dvd_mul,pr.dvd_mul,show (16:ℕ)=2^4 by decide]
  rintro ((e|e)|e)
  · exact nt (pr.dvd_of_dvd_pow e)
  · exact nq (pr.dvd_of_dvd_pow e)
  exact lt.not_ge (pr.dvd_factorial.mp e)

theorem avoid (n : ℕ) (x : Avoid (-(P q b n:ZMod ℓ))) :
    ¬ ℓ∣S q b n ∧ ¬ ℓ∣R q b n ∧ ¬ ℓ∣P q b n := by
  simp only [←ZMod.natCast_eq_zero_iff]
  constructor
  · intro e
    apply x.2.2
    rw [P,Nat.cast_add,Nat.cast_mul,e,mul_zero,zero_add,Nat.cast_ofNat]
  constructor
  · intro e
    apply x.2.1
    have eq : P q b n=2*R q b n+1 := by unfold P R;ring
    rw [eq,Nat.cast_add,Nat.cast_mul,e,mul_zero,zero_add,Nat.cast_one]
  exact fun e => x.1 (by rw [e,neg_zero])

theorem admissible (gt : 7≤q) (a : b%16=11)
    (avoidance : ∀ l : ℕ, l.Prime → 2<l → l≤q → Avoid (-(b:ZMod l))) :
    Admissible q b := by
  intro l pr
  by_cases e : l=2
  · subst l
    refine ⟨0,?_⟩
    simp only [P,R,S,mul_zero,add_zero]
    omega
  have pos := pr.two_le
  let _ : Fact l.Prime := ⟨pr⟩
  by_cases le : l≤q
  · exact ⟨0,avoid 0 (by rw [residues a q 0 (small l pr le)];exact avoidance l pr (by omega) le)⟩
  have ne : (M q:ZMod l)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (big gt l pr (lt_of_not_ge le))
  let v : ZMod l := (-1-b)/(M q:ZMod l)
  refine ⟨v.val,avoid _ ?_⟩
  have t : (P q b v.val:ZMod l)= -1 := by
    rw [equation a,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,
      show (M q:ZMod l)*v= -1-b from mul_div_cancel₀ _ ne]
    ring
  rw [t,neg_neg]
  exact VariableOrbitChainSign.one (by omega)

#print axioms equation
#print axioms residues
#print axioms admissible

end
end Proofs.Beal.VariableOrbitChainAdmissible
