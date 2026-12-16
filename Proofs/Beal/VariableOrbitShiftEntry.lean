module

public import Proofs.Beal.VariableOrbitShiftExtract
public import Proofs.Beal.VariableOrbitShiftSieve
import all Proofs.Beal.VariableOrbitProjectAxisSieve
import Mathlib.Tactic

/-! # Entry from direct real tests without the circular-unit index

Use the ramified axis argument directly at q² dividing the product,
before relaxing to arbitrary pairs in a ramified sieve. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftEntry
open NumberField VariableRealFactor VariableRealUnit
open VariableOrbitShiftPrimary (Tests)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitProjectAxisLinear (Data of_certificate)
open VariableOrbitDiagonalRestricted (Diagonal Ramified)
open VariableOrbitRayTraceInteger (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {B : Type*} [Field B] [NumberField B] [IsCMField B] {v : B}
    (hv : IsPrimitiveRoot v p) (h : VariableAwayFields.Range p q)
    (odd : Odd q) (cp : q.Coprime (p-1)) (checks : Tests hv q)
    {a b c : ℤ}
local notation "Ω" => O B
include hv h cp checks

theorem branches (he : a^p+b^p=c^q) (hc : c≠0) (alt : VariableSum.Alternatives p q a b) :
    RealBranches hv q a b := by
  obtain ⟨hab,e,u,cases,hs,ram,hu,branches⟩ := alt
  have op := hp.out.odd_of_ne_two h.odd.ne'
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have hQ := quadratic_ne_zero hv op he hc
  have nq := hq.out.ne_zero
  refine ⟨hab,u,?_⟩
  rcases branches with ⟨rfl,ha,hq'⟩ | ⟨hd,hq',hn⟩
  · have hp' : ¬ (p:ℤ) ∣ a+b := fun hz => Nat.zero_ne_one (ram.mpr hz)
    obtain ⟨y,hy⟩ := VariableOrbitRayAuxDirect.axis_root hv op checks.direct hab he hp' ha
    simp only [mul_zero,pow_zero,one_mul] at hs
    exact ⟨y,hu,fun hz => hQ (by rw [hy,hz,zero_pow nq]),.inl ⟨hp',ha,hq',hs,hy⟩⟩
  rcases cases with rfl | rfl
  · have hp' : ¬ (p:ℤ) ∣ a+b := fun hz => Nat.zero_ne_one (ram.mpr hz)
    obtain ⟨m,hm⟩ := (VariableBranchCriterion.scale_of_coprime cp).2
    obtain ⟨y,hy⟩ := VariableOrbitRayAuxDirect.unramified_root hv op cop checks.direct
      hm hab he hp' hd hn
    have hne := mul_ne_zero (pow_ne_zero (2*scale p q)
      (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:Ω) ≠ 0)) hQ
    simp only [mul_zero,pow_zero,one_mul] at hs
    exact ⟨y,hu,fun hz => hne (by rw [hy,hz,zero_pow nq,mul_zero]),
      .inr (.inl ⟨hp',hd,hq',hn,hs,hy⟩)⟩
  · have hp' := ram.mp rfl
    obtain ⟨y,hy⟩ := VariableOrbitRayAuxDirect.ramified_root hv op cop checks.direct
      hab he hp' hd hn
    rw [mul_one] at hs
    exact ⟨y,hu,fun hz => hQ (by rw [hy,hz,zero_pow nq,mul_zero]),
      .inr (.inr ⟨hp',hd,hq',hn,hs,hy⟩)⟩

variable [IsCyclotomicExtension {p} ℚ B]
    (slope : p<q → VariableAwaySlope.Sound p q)
    {W : ℕ → ℕ} (weights : Certificate q (-1:(ZMod p)ˣ) W)
    (diag : Diagonal hv q) (ramified : Ramified hv q)
    (axis : ∀ {a b : ℤ} {k : ℕ}, IsCoprime a b → (q:ℤ)^2 ∣ b →
      Data p q k a b v → False)
include odd slope weights diag ramified axis

theorem enter : Entry hv q := by
  have hl : 2 < q := by
    obtain ⟨j,hj⟩ := odd
    have := hq.out.two_le
    omega
  have sound : VariableAwaySlope.Sound p q := by
    rcases lt_or_gt_of_ne h.ne with lt|gt
    · exact VariableAwaySlope.of_lt hl lt
    exact slope gt
  intro a b c hg he hc
  have hf := VariableOrbitJacobiEnter.slope hv h odd sound weights hg he hc
  have op := hp.out.odd_of_ne_two h.odd.ne'
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  obtain ⟨hab,e,u,_,cases,hs,ram,_,_,hu,_⟩ := VariableSum.integer_factors op odd hg he hc
  have split := VariableScalarLift.integer_branches hl (hq.out.coprime_iff_not_dvd.mp cop)
    hab cases he hs hf
  apply branches hv h cp checks he hc
  refine ⟨hab,e,u,cases,hs,ram,hu,?_⟩
  rcases split with ⟨rfl,depth,_⟩ | ⟨depth,ex⟩ | good
  · exfalso
    obtain ⟨k,m,idx⟩ := VariableOrbitProjectRestricted.indices cp
    obtain ⟨y,hy⟩ := VariableOrbitShiftExtract.axis hv op cop hab he cases ram idx checks depth
    rw [mul_one] at hs
    have ne : a+b ≠ 0 := hs.symm ▸ mul_ne_zero
      (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero)) (pow_ne_zero q hu)
    rcases VariableOrbitProjectAxisSieve.axis_or hab depth with db|da
    · exact axis hab db (of_certificate hv h.odd odd cop weights idx hab hs ne hy)
    have swap : quadratic hv b a = quadratic hv a b := by unfold quadratic; ring
    rw [add_comm] at hs ne
    rw [←swap] at hy
    exact axis hab.symm da (of_certificate hv h.odd odd cop weights idx hab.symm hs ne hy)
  · exfalso
    rcases cases with rfl|rfl
    · have idx : (p-1)*0+0=q*0 := by simp
      obtain ⟨y,hy⟩ := VariableOrbitShiftExtract.equal hv op cop hab he (.inl rfl) ram idx
        checks depth ex
      simp only [mul_zero,pow_zero,one_mul] at hs hy
      exact diag hab hs depth ⟨y,hy⟩
    obtain ⟨k,m,idx,no⟩ := ramified
    rw [mul_one] at hs
    exact no hab hs depth (VariableOrbitShiftExtract.equal hv op cop hab he (.inr rfl)
      ram idx checks depth ex)
  exact good

#print axioms branches
#print axioms enter
end
end Proofs.Beal.VariableOrbitShiftEntry
