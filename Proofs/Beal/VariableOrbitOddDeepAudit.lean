module

public import Proofs.Beal.VariableOrbitOddDeepUniform
public import Proofs.Beal.VariableOrbitOddDeepProgression
public import Proofs.Beal.VariableOrbitOddMomentFamily
import Mathlib.Tactic

/-! # Uniform signed transfer after the scalar and visibility checks -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepAudit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitOddReady (Data Remaining Cross)
open VariableOrbitOddDeepUniform (Effects)
open VariableOrbitOddDeepProgression (On Offsets)
open VariableOrbitRayReciprocity (Principal)
open VariableMultiples (Excluded)
open VariableSlope (ScalarTests)
open VariableOrbitUniversalCyclotomic (Visible)
variable {p q c : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ
local notation "B" => CyclotomicField p ℚ
local notation "E" => CyclotomicField (p*q) ℚ
local notation "hv" => IsCyclotomicExtension.zeta_spec p ℚ B
local notation "d₀" => orderOf (q:ZMod p)

def Tail (D : Data p q) : Prop :=
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  VariableOrbitRayAuxDirect.Test hv q ∧
  VariableOrbitRayTraceProfile.Axis p q d₀ ∧ VariableOrbitRayTraceProfile.Infinity p q d₀ ∧
  (∀ t, VariableOrbitRaySmallTests.Early E D.range hv t D.hw D.gen) ∧
  (∀ t, VariableOrbitRaySmallCriterion.Witness E D.range hv t D.hw D.gen)

def Forces (p q : ℕ) : Prop :=
  ∀ {a b c : ℤ}, Int.gcd (Int.gcd a b) c = 1 → a^p+b^p=c^q → (q:ℤ)∣a*b*c

omit hp hq in
theorem force (eff : Effects p q) : Forces p q := by
  intro a b c hg he
  by_cases hc : c=0
  · simp [hc]
  rcases eff.2.1 hg he hc with h|h
  · exact dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide : 2≠0)).trans h.1) _
  exact dvd_mul_of_dvd_right h.2.1 _

def Pass (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  ScalarTests p q ∧ Odd (orderOf (q:ZMod p)) ∧ q ≤ orderOf (q:ZMod p) ∧
  Effects p q ∧ Forces p q ∧ ∀ D : Data p q, Remaining D ↔ Tail D

theorem pass (lt : q<p) (hl : 3<q) (off : Offsets q c) (onLine : On q c p)
    (size : q^(q-2)≤p) (eff : Effects p q) : Pass p q := by
  obtain ⟨s,o⟩ := off.2.2.2 p hp.out lt onLine
  have odd := hq.out.odd_of_ne_two (by omega)
  have deg := VariableOrbitRayShiftLarge.enough (p:=p) (q:=q) odd o size
  refine ⟨s,o,deg,eff,fun {_ _ _} => force eff,?_⟩
  intro D
  constructor
  · rintro ⟨_,u,a,b,_,e,f⟩
    exact ⟨u,a,b,e,f⟩
  rintro ⟨u,a,b,e,f⟩
  refine ⟨s,u,a,b,?_,e,f⟩
  intro t i
  exact VariableOrbitRayShiftLarge.visible D.range t D.odd
    (VariableOrbitRayOrbitSum.primitive D.hw (Units.ne_zero i)) o deg

theorem integer (recip : Principal) (good : Pass p q) (D : Data p q)
    (tail : Tail D) : Excluded p q :=
  VariableOrbitOddReady.apply D recip ((good.2.2.2.2.2 D).mpr tail) good.2.2.2.1.1

def Candidates (q c : ℕ) : Set ℕ :=
  {p | q<p ∧ q^(q-2)≤p ∧ p.Prime ∧ On q c p}

def Passing (q c : ℕ) [Fact q.Prime] : Set ℕ :=
  {p | p∈Candidates q c ∧ ∃ pr : p.Prime,
    let _ : Fact p.Prime := ⟨pr⟩
    Pass p q}

def Ready (q c : ℕ) [Fact q.Prime] : Set ℕ :=
  {p | p∈Candidates q c ∧ ∃ pr : p.Prime,
    let _ : Fact p.Prime := ⟨pr⟩
    ∃ D : Data p q, Tail D}

theorem many (hl : 3<q) (off : Offsets q c) : (Candidates q c).Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p,⟨pr,lt,e⟩,big⟩ := Set.infinite_iff_exists_gt.mp
    (VariableOrbitOddDeepProgression.infinite hl off) (max N (q^(q-2)))
  exact ⟨p,⟨lt,by omega,pr,e⟩,by omega⟩

theorem transfer (recip : Principal) (ok : Passing q c=Candidates q c)
    (h : (Ready q c).Infinite) : {p | p∈Candidates q c ∧ Excluded p q}.Infinite := by
  apply h.mono
  rintro p ⟨mem,pr,D,tail⟩
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨_,_,good⟩ := (show p ∈ Passing q c by rw [ok];exact mem)
  exact ⟨mem,integer recip good D tail⟩

#print axioms pass
#print axioms integer
#print axioms many
#print axioms transfer

end
end Proofs.Beal.VariableOrbitOddDeepAudit
