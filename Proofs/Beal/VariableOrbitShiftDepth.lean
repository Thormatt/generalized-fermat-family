module

public import Proofs.Beal.VariableRoot
public import Proofs.Beal.VariableOrbitProjectAxisNormalize
import Mathlib.Tactic

/-! # The shifted axis denominator is a unit and its normalized first digit is a monomial -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftDepth
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCusp
variable {q m : ℕ} [hq : Fact q.Prime] {a b D : ℤ}

theorem extract (cop : IsCoprime a b) (depth : (q:ℤ)^2 ∣ b) (nz : b≠0) :
    ¬ (q:ℤ) ∣ a ∧ ∃ (m : ℕ) (D : ℤ), 1 ≤ m ∧ b=(q:ℤ)^(m+1)*D ∧ ¬ (q:ℤ) ∣ D := by
  have pr := Nat.prime_iff_prime_int.mp hq.out
  refine ⟨fun da => pr.not_isUnit (cop.isUnit_of_dvd' da
    ((dvd_pow_self (q:ℤ) (by decide : 2≠0)).trans depth)),?_⟩
  obtain ⟨w,hw⟩ := depth
  have nw : w≠0 := by rintro rfl; simp at hw; contradiction
  obtain ⟨D,hd,nd⟩ := (pr.finiteMultiplicity_iff_ne_zero.mpr nw).exists_eq_pow_mul_and_not_dvd
  refine ⟨1+multiplicity (q:ℤ) w,D,by omega,?_,nd⟩
  rw [show 1+multiplicity (q:ℤ) w+1=2+multiplicity (q:ℤ) w by omega,
    pow_add,mul_assoc,←hd,hw]

variable {R M L : Type*} [CommRing R] [Field M] [Field L]
variable [CharP M q] [IsAdicComplete (Ideal.span {(q:R)}) R]
variable {π : R →+* M} {ι : R →+* L}

omit hq in
theorem lift (surj : Function.Surjective π) (ker : ∀ r, π r=0 ↔ (q:R) ∣ r)
    (unit : ¬ (q:ℤ) ∣ a) (power : b=(q:ℤ)^(m+1)*D) (z : R) (ι : R →+* L) :
    ∃ t c : R, ι t=(b:L)*ι z/((a:L)+b*ι z) ∧ π t=0 ∧
      t*(1-t)=(q:R)^(m+1)*c ∧ π c=(D:M)/(a:M)*π z := by
  have ha : (a:M)≠0 := mt (CharP.intCast_eq_zero_iff M q a).mp unit
  have db : (b:R)=(q:R)^(m+1)*D := by rw [power];push_cast;rfl
  have bn : (b:M)=0 := by rw [power];push_cast;rw [CharP.cast_eq_zero M q,zero_pow (by omega),zero_mul]
  have hu : IsUnit ((a:R)+b*z) := unit_of_residue surj ker (by
    rw [map_add,map_mul,map_intCast,map_intCast,bn,zero_mul,add_zero];exact ha)
  obtain ⟨u,inv⟩ := isUnit_iff_exists_inv.mp hu
  have hi := congrArg ι inv
  rw [map_mul,map_add,map_mul,map_intCast,map_intCast,map_one] at hi
  have hr := congrArg π inv
  rw [map_mul,map_add,map_mul,map_intCast,map_intCast,map_one,bn,zero_mul,add_zero] at hr
  let t := (b:R)*z*u
  have rt : π t=0 := by simp only [t,map_mul,map_intCast,bn,zero_mul]
  refine ⟨t,(D:R)*z*u*(1-t),?_,rt,?_,?_⟩
  · simp only [t,map_mul,map_intCast,eq_inv_of_mul_eq_one_right hi,div_eq_mul_inv]
  · have eq : t=(q:R)^(m+1)*((D:R)*z*u) := by dsimp [t];rw [db];ring
    rw [←mul_assoc,←eq]
  · rw [map_mul,map_mul,map_mul,map_intCast,map_sub,map_one,rt,sub_zero,mul_one,
      eq_inv_of_mul_eq_one_right hr,div_eq_mul_inv];ring

#print axioms extract
#print axioms lift

end
end Proofs.Beal.VariableOrbitShiftDepth
