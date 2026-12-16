module

public import Proofs.Beal.VariableOrbitOddMomentFinite
import Mathlib.Tactic

/-! # Uniform initial slope test at the right prime 5 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentFive
open VariableOrbitOddMomentSpecial VariableOrbitOddMomentFinite VariableOrbitOddMomentPeriod
open VariableOrbitOddMomentCarry (span)
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

scoped instance prime : Fact (Nat.Prime 5) := ⟨by decide⟩

def codes3 : ℕ → ℕ → ℕ × ℕ
  | 2, 4 => (3, 197376)
  | 3, 4 => (3, 197376)
  | _, _ => (0, 0)

theorem checked3 : batch 5 300 3 codes3 = true := by decide +kernel

def codes7 : ℕ → ℕ → ℕ × ℕ
  | 2, 3 => (3, 196611)
  | 3, 3 => (3, 196611)
  | _, _ => (0, 0)

theorem checked7 : batch 5 300 7 codes7 = true := by decide +kernel

def codes9 : ℕ → ℕ → ℕ × ℕ
  | 2, 0 => (15, 77985866491599701414758888085914880)
  | 3, 0 => (15, 77985866491599701414758888085914880)
  | _, _ => (0, 0)

theorem checked9 : batch 5 300 9 codes9 = true := by decide +kernel

def codes13 : ℕ → ℕ → ℕ × ℕ
  | 2, 1 => (2, 514)
  | 3, 1 => (2, 514)
  | _, _ => (0, 0)

theorem checked13 : batch 5 300 13 codes13 = true := by decide +kernel

def codes17 : ℕ → ℕ → ℕ × ℕ
  | 2, 3 => (2, 514)
  | 3, 3 => (2, 514)
  | _, _ => (0, 0)

theorem checked17 : batch 5 300 17 codes17 = true := by decide +kernel

def codes19 : ℕ → ℕ → ℕ × ℕ
  | 2, 0 => (75, 814451287294847160798458647075804064751657697313520208410967064158829644103318971634767499546737573936706909708184366788192999341437796385637923647508246455377738924801196035)
  | 3, 0 => (75, 814451287294847160798458647075804064751657697313520208410967064158829644103318971634767499546737573936706909708184366788192999341437796385637923647508246455377738924801196035)
  | _, _ => (0, 0)

theorem checked19 : batch 5 300 19 codes19 = true := by decide +kernel

theorem test {p : ℕ} [hp : Fact p.Prime] {R : Type*} [Field R] [Algebra (ZMod 5) R]
    {w : R} (hw : IsPrimitiveRoot w p) (lt : 5<p) (ne : p%5≠1) (ok : (p+1)%25≠0)
    (l d : ZMod 5) : Target R p l d := by
  have u := subcase (p:=p) (q:=5) 2 (by omega) (by decide) (by decide)
  have h := subcase (p:=p) (q:=5) 5 lt (by decide) (by decide)
  have g : p%span 5%5≠1 := by rw [span,Nat.mod_mul_right_mod]; exact ne
  have step (a : ℕ) (ha : a.Prime) (small : a<p) : a.Coprime p :=
    (Nat.coprime_primes ha hp.out).mpr small.ne
  have cp : Nat.Coprime 300 p := by
    rw [show 300 = 2^2 * 3 * 5^2 by decide]
    exact (((step 2 (by decide) (by omega)).pow_left 2).mul_left
      (step 3 (by decide) (by omega))).mul_left ((step 5 (by decide) lt).pow_left 2)
  have cases : p%span 5=3 ∨ p%span 5=7 ∨ p%span 5=9 ∨ p%span 5=13 ∨ p%span 5=17 ∨ p%span 5=19 := by
    have lim : p % span 5 < 20 := Nat.mod_lt _ (by decide)
    generalize p % span 5 = a at u h g lim ⊢
    omega
  rcases cases with r3|r7|r9|r13|r17|r19
  · exact target lt (by decide) ok cp hw ne (c:=codes3) (by rw [r3]; exact checked3) l d
  · exact target lt (by decide) ok cp hw ne (c:=codes7) (by rw [r7]; exact checked7) l d
  · exact target lt (by decide) ok cp hw ne (c:=codes9) (by rw [r9]; exact checked9) l d
  · exact target lt (by decide) ok cp hw ne (c:=codes13) (by rw [r13]; exact checked13) l d
  · exact target lt (by decide) ok cp hw ne (c:=codes17) (by rw [r17]; exact checked17) l d
  · exact target lt (by decide) ok cp hw ne (c:=codes19) (by rw [r19]; exact checked19) l d

#print axioms test

end Proofs.Beal.VariableOrbitOddMomentFive
