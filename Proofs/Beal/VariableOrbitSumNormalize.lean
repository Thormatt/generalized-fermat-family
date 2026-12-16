module

public import Proofs.Beal.VariableOrbitSumDifference
import Mathlib.Tactic

/-! # Only the signed product needs to vanish after localization -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSumNormalize
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitDefectAverage (trace commute stable)
open VariableOrbitTameNormalize (space)
open VariableOrbitFixedNormalize (invert)
open VariableOrbitFixedAverage (Character eigen defect)

variable {C F : Type*} [CommGroup C] [CommGroup F]
    (S : C →* C) {q r a b : ℕ} (h : Character q r a b)
    (tors : ∀ x : C, x^q=1) (order : ∀ x : C, S^[r] x=x)
    (t : C →* C)

include h tors order in
theorem normalize [hp : Fact q.Prime] (P : Subgroup C) (J : C →* C)
    (pres : ∀ z ∈ P, S z ∈ P) (comm : Function.Commute J S)
    (conj : ∀ z, t (S z)=S (t^[b] z))
    {z d : C} {n : ℤ} (pz : z∈P) (jz : J z=z⁻¹)
    (fixed : t d=d) (base : S d=d)
    (hn : ¬(q:ℤ) ∣ n) (eq : t z/z=d^n) :
    ∃ y ∈ space P J S b, t y/y=d ∧
      ∀ f : C →* F, (∀ z, f z=1 → f (S z)=1) → f z=1 → f y=1 := by
  have prime : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have inv : ¬(q:ℤ) ∣ n*r := fun bad => (prime.dvd_or_dvd bad).elim hn h.scale
  have rel := defect S h tors t conj (by rw [map_zpow,fixed] : t (d^(n))=d^(n))
    (by rw [map_zpow,base]) eq r
  rw [←zpow_natCast,←zpow_mul] at rel
  obtain ⟨j,hj⟩ := invert t inv (tors d) rel
  refine ⟨(trace S a r z)^j,(space P J S b).zpow_mem ?_ j,hj,?_⟩
  · refine ⟨stable S a (·∈P) P.one_mem (fun _ _ => P.mul_mem)
        (fun u hu => P.pow_mem (pres u hu) a) r pz,?_,eigen S h tors order z⟩
    rw [commute S a J comm,jz,map_inv]
  · intro f st fz
    have m : trace S a r z ∈ f.ker :=
      stable S a (· ∈ f.ker) f.ker.one_mem (fun _ _ => f.ker.mul_mem)
        (fun u hu => f.ker.pow_mem (show S u ∈ f.ker from st u hu) a) r fz
    exact f.ker.zpow_mem m j


theorem ratio (J : C →* C) {x d : C} {k n : ℤ} (sign : x*J x=d^k) (jd : J d=d)
    (fixed : t d=d) (eq : t x/x=d^n) :
    J (x/J x)=(x/J x)⁻¹ ∧ t (x/J x)/(x/J x)=d^(n*2) := by
  have jx : J (J x)=x := by
    apply mul_left_cancel (a:=J x)
    rw [←map_mul,sign,map_zpow,jd,←sign,mul_comm]
  have hx : x/J x=x^2/d^k := by
    rw [←sign,sq,mul_div_mul_left_eq_div]
  constructor
  · rw [map_div,jx,inv_div]
  · rw [hx,map_div,map_pow,map_zpow,fixed,div_div_div_cancel_right,←div_pow,eq,zpow_mul]
    norm_num

#print axioms normalize
#print axioms ratio

end
end Proofs.Beal.VariableOrbitSumNormalize
