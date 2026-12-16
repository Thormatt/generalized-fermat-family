module

public import Proofs.Beal.VariableOrbitSlopeFilter
import Mathlib.Tactic

/-! # An exact trace gcd criterion including both homogeneous congruences -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeNormalized
open Polynomial VariableSlope VariableCrossBuckets VariableAwaySlope
open VariableOrbitSlopeChebyshev (U trace)
open VariableOrbitSlopeTrace (active column)
open VariableOrbitSlopeCommon (common)
open VariableOrbitSlopeFilter (combined both either)
open VariableOrbitSlopeQuotient (π)
open VariableOrbitSlopeRoots (generator point valid factor)
open VariableOrbitSlopeBound (unique)
noncomputable section
set_option maxHeartbeats 1350000

def Test (p q : ℕ) [Fact q.Prime] : Prop :=
  ∀ x : ZMod q, (U ((q-1)/2)).eval x=0 → (combined p q).eval x≠0

instance (p q : ℕ) [Fact q.Prime] : Decidable (Test p q) := by
  unfold Test
  infer_instance

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "R" => ZMod (q^2)

omit hp in
theorem test (odd : Odd q) : Test p q ↔ IsCoprime (U ((q-1)/2)) (combined p q) := by
  constructor
  · intro ok
    obtain ⟨g,hg⟩ := generator q
    rw [factor hg odd]
    apply IsCoprime.prod_left
    intro i _
    rw [(irreducible_X_sub_C _).coprime_iff_not_dvd,dvd_iff_isRoot]
    obtain ⟨nz,ne1,neg⟩ := valid hg i
    exact ok (point g i) (VariableOrbitSlopePeriod.root odd nz ne1 neg)
  rintro ⟨A,B,e⟩ x h eq
  have id := congrArg (Polynomial.eval x) e
  rw [eval_add,eval_mul,eval_mul,h,eq,mul_zero,mul_zero,zero_add,eval_one] at id
  exact zero_ne_one id

theorem realized (ne : q≠p) (po : Odd p) (odd : Odd q) {x : Q}
    (hx : (U ((q-1)/2)).eval x=0) (hy : (combined p q).eval x=0) :
    ∃ t : R, trace (π q t)=x ∧ π q t≠0 ∧ π q t≠1 ∧ π q t≠ -1 ∧
      cyclotomic p R ∣ crossDifference q 1 t ∧ (admissible p q 0 t ∨ admissible p q 1 t) := by
  obtain ⟨y,z⟩ := (VariableOrbitSlopeFilter.root p x).mp hy
  obtain ⟨u,ex,nz,ne1,neg,t,e,hd⟩ := VariableOrbitSlopeExact.realized ne po odd hx y
  subst u
  subst x
  exact ⟨t,rfl,nz,ne1,neg,hd,(either ne po nz hd hx).mp z⟩

theorem checked (ne : q≠p) (po : Odd p) (odd : Odd q) (ok : Test p q) :
    Normalized p q := by
  intro t hd admiss
  by_cases zero : π q t=0
  · left
    refine unique ne po hd (zero.trans (map_zero _).symm) ?_
    simp [crossDifference]
  right
  by_cases one : π q t=1
  · left
    exact unique ne po hd (one.trans (map_one _).symm) (by simp [crossDifference])
  right
  by_cases neg : π q t= -1
  · rw [add_eq_zero_iff_eq_neg']
    refine unique ne po hd (by rw [map_neg,map_one,neg]) ?_
    rw [crossDifference,map_neg,map_one,one_mul,one_mul,
      show (-1:R[X])+X = -(1 + -1 * X) by ring,
      show (-1:R[X])+X^q = -(1 + -1 * X^q) by ring,odd.neg_pow]
    ring
  have hx := VariableOrbitSlopePeriod.root odd zero one neg
  exfalso
  apply ok _ hx
  apply (VariableOrbitSlopeFilter.root p _).mpr
  refine ⟨?_,(either ne po zero hd hx).mpr admiss⟩
  apply (VariableOrbitSlopeCommon.roots (p:=p) (active p q) _).mpr
  exact fun i hi => VariableOrbitSlopeTrace.root odd t zero one neg hi (bucket_zero ne hd i)

theorem criterion (ne : q≠p) (po : Odd p) (odd : Odd q) :
    IsCoprime (U ((q-1)/2)) (combined p q) ↔ Normalized p q := by
  rw [←test odd]
  refine ⟨checked ne po odd,fun ok x hx hy => ?_⟩
  obtain ⟨t,_,nz,ne1,neg,hd,admiss⟩ := realized ne po odd hx hy
  rcases ok t hd admiss with ht|ht|ht
  · exact nz (by rw [ht,map_zero])
  · exact ne1 (by rw [ht,map_one])
  rw [add_eq_zero_iff_eq_neg'] at ht
  exact neg (by rw [ht,map_neg,map_one])

theorem sound (ne : q≠p) (po : Odd p) (odd : Odd q)
    (ok : IsCoprime (U ((q-1)/2)) (combined p q)) : Sound p q :=
  VariableAwaySlope.sound ((criterion ne po odd).mp ok) odd

theorem partial_test (ne : q≠p) (po : Odd p) (odd : Odd q)
    {s : Finset ℕ} (hs : s ⊆ active p q)
    (ok : IsCoprime (U ((q-1)/2)) (gcd (s.gcd (fun i => column p q i)) (both p q))) :
    Normalized p q := by
  apply (criterion ne po odd).mp
  apply ok.of_isCoprime_of_dvd_right
  unfold combined
  exact dvd_gcd ((gcd_dvd_left _ _).trans
    (Finset.dvd_gcd fun _ hi => Finset.gcd_dvd (hs hi))) (gcd_dvd_right _ _)

#print axioms test
#print axioms realized
#print axioms checked
#print axioms criterion
#print axioms sound
#print axioms partial_test

end
end Proofs.Beal.VariableOrbitSlopeNormalized
