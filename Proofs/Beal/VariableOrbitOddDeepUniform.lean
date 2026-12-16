module

public import Proofs.Beal.VariableOrbitOddDeepOrdinary
public import Proofs.Beal.VariableOrbitOddStrongInfinite
import Mathlib.Tactic

/-! # Uniform transfer to signed restrictions and exact prime witnesses -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepUniform
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddMomentNonzero (Ordinary)
open VariableOrbitOddStrongInfinite (Exact Many upgrade many_of_each)
open VariableOrbitOddStrongPrime (Special Witness special_of_cross witness_of_bad)
open VariableOrbitOddReady (Cross)
open VariableOrbitOddCharacter (Test)
open VariableSlope (ScalarTests)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def Restricted (p q : ℕ) : Prop :=
  ∀ {a b c : ℤ}, Int.gcd (Int.gcd a b) c = 1 → a^p+b^p=c^q → c≠0 →
    ((q:ℤ)^2 ∣ a*b ∧ ¬(p:ℤ) ∣ a+b ∧ ¬(q:ℤ) ∣ a+b) ∨
    ((q:ℤ)^q ∣ a+b ∧ (q:ℤ) ∣ c ∧ ¬(q:ℤ) ∣ a*b)

def Factors (p q : ℕ) : Prop :=
  ∀ {a b : ℤ}, IsCoprime a b → ¬Special q a b → ∃ r, Exact p q r a b

def Effects (p q : ℕ) : Prop := Cross p q ∧ Restricted p q ∧ Factors p q

theorem test (lt : q<p) (hl : 2<q) (ok : Ordinary p q) : Test (AlgebraicClosure (ZMod q)) p q := by
  let R := AlgebraicClosure (ZMod q)
  let _ : NeZero (p:ZMod q) := ⟨VariableOrbitOddMomentLinear.p_ne lt⟩
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot R p
  intro l d f
  obtain ⟨F,read,g⟩ := VariableOrbitOddStrongTests.boundary hw lt hl ok l d
  exact g (f F read)

theorem restrict (lt : q<p) (hl : 2<q) (s : ScalarTests p q)
    (cross : Cross p q) : Restricted p q := by
  intro a b c hg he hc
  obtain ⟨hab,e,u,v,cases,hs,ram,_,ec,_⟩ := VariableSum.integer_factors
    (hp.out.odd_of_ne_two (by omega)) (hq.out.odd_of_ne_two hl.ne') hg he hc
  rcases VariableSlope.integer_branches hl s hab cases he hs (cross hg he hc) with
    ⟨e0,d,nu⟩|⟨_,du,unit⟩
  · refine .inl ⟨d,fun r => Nat.zero_ne_one (e0.symm.trans (ram.mpr r)),?_⟩
    rw [hs,e0,mul_zero,pow_zero,one_mul]
    exact fun h => nu ((Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow h)
  refine .inr ⟨?_,?_,unit⟩
  · rw [hs]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd du q) _
  rw [ec]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right du _) _

theorem effects (lt : q<p) (hl : 2<q) (s : ScalarTests p q) (ok : Ordinary p q) :
    Effects p q := by
  have t := test lt hl ok
  have cross : Cross p q := VariableOrbitOddCharacter.cross lt hl t
  refine ⟨fun {_ _ _} => cross,fun {_ _ _} => restrict lt hl s cross,?_⟩
  intro a b cop off
  have sum := VariableOrbitOddStrongExamples.nonzero (hp.out.odd_of_ne_two (by omega)) off
  apply upgrade (hl.trans lt) cop
  apply witness_of_bad sum
  exact fun good => off (special_of_cross hl cop
    (VariableOrbitOddStrongCross.cross lt hl t cop sum good))

#print axioms test
#print axioms restrict
#print axioms effects

end
end Proofs.Beal.VariableOrbitOddDeepUniform
