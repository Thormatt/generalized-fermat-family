module

public import Proofs.Beal.VariableOrbitOddMomentDirichlet
import Mathlib.Tactic

/-! # Three uniform slope theorems and the residual signed criterion -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentFamily
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitOddReady (Data Remaining Cross)
open VariableOrbitOddMomentDirichlet (Good)
open VariableOrbitBernoulliSeven (residues)
open VariableOrbitBernoulliSevenFamily (Primes)
open VariableOrbitRayReciprocity (Principal)
open VariableSlope (ScalarTests)
open VariableMultiples (Excluded)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem slope (lt : q<p) (tag : q=3 ∨ q=5 ∨ q=7) (s : ScalarTests p q) : Cross p q := by
  intro a b c
  rcases tag with rfl|t
  · have ne := (VariableOrbitOddMomentPrimes.bounds s (by decide) (by decide)).1
    have off : p%3≠0 := fun h => s.away (Nat.dvd_of_mod_eq_zero h)
    obtain ⟨n,e⟩ := hp.out.odd_of_ne_two (by omega)
    apply VariableOrbitOddMomentThree.slope (by omega)
  apply VariableOrbitOddMomentPrimes.scalar lt t s

theorem integer (recip : Principal) (D : Data p q) (tag : q=3 ∨ q=5 ∨ q=7)
    (h : Remaining D) : Excluded p q :=
  VariableOrbitOddReady.apply D recip h (fun {_ _ _} => slope D.lt tag h.1)

section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

local notation "B" => CyclotomicField p ℚ
local notation "E" => CyclotomicField (p*7) ℚ
local notation "hv" => IsCyclotomicExtension.zeta_spec p ℚ B
local notation "d₀" => orderOf (7:ZMod p)

def Tail (D : Data p 7) : Prop :=
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  VariableOrbitRayAuxDirect.Test hv 7 ∧
  VariableOrbitRayTraceProfile.Axis p 7 d₀ ∧ VariableOrbitRayTraceProfile.Infinity p 7 d₀ ∧
  (∀ t, VariableOrbitRaySmallTests.Early E D.range hv t D.hw D.gen) ∧
  (∀ t, VariableOrbitRaySmallCriterion.Witness E D.range hv t D.hw D.gen)

theorem reduce (D : Data p 7) (r : p%392 ∈ residues) : Remaining D ↔ Tail D := by
  obtain ⟨s,_,ax,d⟩ := VariableOrbitOddMomentLines.lines D.lt r
  constructor
  · rintro ⟨_,u,a,b,_,e,f⟩
    exact ⟨u,a,b,e,f⟩
  rintro ⟨u,a,b,e,f⟩
  refine ⟨s,u,a,b,?_,e,f⟩
  intro t i
  exact VariableOrbitRayShiftLarge.visible D.range t D.odd
    (VariableOrbitRayOrbitSum.primitive D.hw (Units.ne_zero i))
    (VariableOrbitBernoulliLocal.odd_order ax) d

def Ready (a : ℕ) : Set ℕ :=
  {p | p%392=a ∧ ∃ h : p.Prime,
    let _ : Fact p.Prime := ⟨h⟩
    ∃ D : Data p 7, Tail D}

theorem transfer (recip : Principal) {a : ℕ} (ha : a∈residues) (many : (Ready a).Infinite) :
    {p | p∈Primes a ∧ Excluded p 7}.Infinite := by
  apply many.mono
  rintro p ⟨e,pr,D,h⟩
  let _ : Fact p.Prime := ⟨pr⟩
  exact ⟨⟨D.lt,pr,e⟩,integer recip D (by decide) ((reduce D (e.symm ▸ ha)).mpr h)⟩
end

def Signed : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], ∀ D : Data p q,
    (q=3 ∨ q=5 ∨ q=7) → Remaining D → Excluded p q

def Placements : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], ∀ D : Data p q,
    (q=3 ∨ q=5 ∨ q=7) → Remaining D →
    ∀ {A B C x y z : ℕ}, A≠0 → B≠0 → C≠0 →
      ((p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
        (p ∣ x ∧ q ∣ y ∧ p ∣ z)) →
      A^x + B^y = C^z → 1 < Finset.gcd {A,B,C} id

def Many : Prop :=
  (∀ a ∈ residues, Good a = Primes a ∧ (Good a).Infinite) ∧
  (∀ a : ℕ, a<25 → Nat.Coprime a 25 → a%5≠1 → a≠24 →
    Set.Infinite {p : ℕ | p.Prime ∧ 5<p ∧ p%25=a ∧ Cross p 5}) ∧
  (∀ a : ℕ, a<49 → Nat.Coprime a 49 → a%7≠1 → a≠48 →
    Set.Infinite {p : ℕ | p.Prime ∧ 7<p ∧ p%49=a ∧ Cross p 7}) ∧
  Set.Infinite {p : ℕ | p.Prime ∧ p%6=5 ∧ Cross p 3}

theorem many : Many :=
  ⟨fun _ h => ⟨VariableOrbitOddMomentDirichlet.exact_set h,
     VariableOrbitOddMomentDirichlet.infinite h⟩,
   fun _ => VariableOrbitOddMomentDirichlet.five,
   fun _ => VariableOrbitOddMomentDirichlet.seven,VariableOrbitOddMomentInfinite.progression⟩

theorem verify (recip : Principal) : Many ∧ Signed ∧ Placements ∧
    ∀ a ∈ residues, (Ready a).Infinite → {p | p∈Primes a ∧ Excluded p 7}.Infinite := by
  refine ⟨many,fun _ _ _ _ => integer recip,?_,fun _ => transfer recip⟩
  intro p q hp hq D tag h A B C x y z a b c sig eq
  exact VariableMultiples.multiples (integer recip D tag h)
    (hp.out.odd_of_ne_two D.range.odd.ne') a b c sig eq

#print axioms slope
#print axioms integer
#print axioms reduce
#print axioms transfer
#print axioms many
#print axioms verify

end
end Proofs.Beal.VariableOrbitOddMomentFamily
