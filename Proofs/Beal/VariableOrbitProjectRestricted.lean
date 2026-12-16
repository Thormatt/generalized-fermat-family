module

public import Proofs.Beal.VariableOrbitProjectUniform
public import Proofs.Beal.VariableOrbitRayAuxArtin
public import Proofs.Beal.VariableOrbitCompositeFamily
public import Proofs.Beal.VariableOrbitClassInput
import Mathlib.Tactic

/-! # A single mixed table discharges both restricted diagonal obligations -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectRestricted
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableRealFactor VariableOrbitDiagonalRestricted
open VariableOrbitJacobiFamily (root positive)
open VariableOrbitCompositeKill (Table)
open VariableOrbitCompositeFamily (primitive_generator)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayAuxArtin (Laws)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (hv : IsPrimitiveRoot v p)
    (h : VariableAwayFields.Range p q) (large : 7≤q)
    (deg : 1<orderOf (q:ZMod p)) (cop : q.Coprime (orderOf (q:ZMod p)))
    (base : VariableQuotient.NoInvertedClasses q B) (table : Table h.ne.symm)
    (laws : Laws)
local notation "E" => CyclotomicField (p*q) ℚ
local notation "U" => (ZMod p)ˣ
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

set_option maxHeartbeats 3800000

include hv large deg cop base table laws in
theorem uniform {a b u : ℤ} {e k : ℕ} {y : O B} (ab : IsCoprime a b)
    (sum : a+b=(p:ℤ)^e*u^q) (depth : (q:ℤ)^2 ∣ a-b)
    (factor : (p:O B)^(2*k)*quadratic hv a b = (4-delta hv)*y^q) : False := by
  let _ : Fact (Odd q) := ⟨hq.out.odd_of_ne_two (by omega)⟩
  obtain ⟨w,hw⟩ := root h
  obtain ⟨g,gen⟩ := primitive_generator q
  exact VariableOrbitProjectUniform.exclude E h hv hw
    (GaloisField.finrank q (positive h).ne').symm gen laws.artin laws.detect
    base table large deg cop ab sum depth factor

omit hp in
theorem indices (cp : q.Coprime (p-1)) : ∃ k m, (p-1)*k+1=q*m := by
  have nz : ((p-1:ℕ):ZMod q)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact hq.out.coprime_iff_not_dvd.mp cp
  let k := (-(((p-1:ℕ):ZMod q)⁻¹)).val
  have e : q ∣ (p-1)*k+1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    unfold k
    rw [ZMod.natCast_zmod_val,mul_neg,mul_inv_cancel₀ nz,neg_add_cancel]
  exact ⟨k,e⟩

include h in
theorem order (cp : q.Coprime (p-1)) : q.Coprime (orderOf (q:ZMod p)) := by
  have nz : (q:ZMod p)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact hp.out.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp.out hq.out).mpr h.ne.symm)
  exact cp.of_dvd_right (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))

include large deg table laws in
theorem both {W : ℕ → ℕ} (test : Certificate q (-1:U) W)
    (cp : q.Coprime (p-1)) : Diagonal hv q ∧ Ramified hv q := by
  have b := VariableOrbitClassInput.of_inverse hv h.odd (hq.out.odd_of_ne_two (by omega)) test
  have c := order h cp
  constructor
  · rintro a d u ad sum depth ⟨y,eq⟩
    exact uniform hv h large deg c b table laws (e:=0) (k:=0) (u:=u) (y:=y) ad
      (by simpa using sum) depth (by simpa using eq)
  obtain ⟨k,m,hm⟩ := indices cp
  refine ⟨k,m,hm,?_⟩
  rintro a d u ad sum depth ⟨y,eq⟩
  exact uniform hv h large deg c b table laws ad sum depth eq

#print axioms uniform
#print axioms both

end
end Proofs.Beal.VariableOrbitProjectRestricted
