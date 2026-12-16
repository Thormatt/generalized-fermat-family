module

public import Proofs.Beal.VariableOrbitFixedNormalize
import Mathlib.Tactic

/-! # Tame averaging including the invariant component -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFixedAverage
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitDefectAverage (trace shift iter step commute stable)
open VariableOrbitTameNormalize (space)
open VariableOrbitFixedNormalize (signed invert)

/-- No coprimality assumption on b−1. -/
structure Character (q r a b : ℕ) : Prop where
  inv : b*a ≡ 1 [MOD q]
  period : a^r ≡ 1 [MOD q]
  scale : ¬(q:ℤ) ∣ (r:ℤ)

theorem invariant {q r : ℕ} (hr : ¬(q:ℤ) ∣ (r:ℤ)) : Character q r 1 1 :=
  ⟨by rw [one_mul],by rw [one_pow],hr⟩

variable {C F : Type*} [CommGroup C] [CommGroup F]
    (S : C →* C) {q r a b : ℕ} (h : Character q r a b)
    (tors : ∀ x : C, x^q=1) (order : ∀ x : C, S^[r] x=x)

include h tors order in
theorem eigen (x : C) : S (trace S a r x) = trace S a r x ^ b := by
  have u := shift S a x r
  rw [iter,order,pow_eq_pow_of_modEq h.period (tors x),pow_one,mul_comm _ x] at u
  have f : (S (trace S a r x))^a = trace S a r x := mul_left_cancel u
  conv_rhs =>
    rw [←f,←pow_mul,mul_comm a b,pow_eq_pow_of_modEq h.inv (tors _),pow_one]


variable (t : C →* C)

include h tors in
theorem defect (conj : ∀ z, t (S z)=S (t^[b] z))
    {x e : C} (fixed : t e=e) (fix : S e=e) (eq : t x/x=e) (n : ℕ) :
    t (trace S a n x)/trace S a n x=e^n := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    rw [step,map_mul,mul_div_mul_comm,eq,pow_succ']
    congr 1
    change t ((S _)^a) / (S _)^a=_
    rw [map_pow,←div_pow,VariableOrbitCubicTrace.rotated S t conj
      (show t (e^n)=e^n by rw [map_pow,fixed]) ih,
      map_pow,fix,←pow_mul,pow_eq_pow_of_modEq h.inv (tors _),pow_one]


include h tors order in
theorem normalize [hp : Fact q.Prime] (odd : Odd q) (P : Subgroup C) (J : C →* C)
    (pres : ∀ z ∈ P, S z ∈ P) (comm : Function.Commute J S)
    (conj : ∀ z, t (S z)=S (t^[b] z))
    {x d : C} {k n : ℤ} (px : x∈P) (pj : J x∈P)
    (sign : x*J x=d^k) (jd : J d=d) (fixed : t d=d) (base : S d=d)
    (hn : ¬(q:ℤ) ∣ n) (eq : t x/x=d^n) :
    ∃ y ∈ space P J S b, t y/y=d ∧
      ∀ f : C →* F, (∀ z, f z=1 → f (S z)=1) → f x=1 → f d=1 → f y=1 := by
  obtain ⟨z,pz,jz,ez,vz⟩ := signed (F:=F) P J t px pj sign jd fixed eq
  have prime : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have h2 : ¬(q:ℤ) ∣ 2 := by
    exact_mod_cast (hp.out.coprime_iff_not_dvd.mp odd.coprime_two_right)
  have inv : ¬(q:ℤ) ∣ n*2*r := fun bad =>
    (prime.dvd_or_dvd bad).elim (fun v => (prime.dvd_or_dvd v).elim hn h2) h.scale
  have rel := defect S h tors t conj (by rw [map_zpow,fixed] : t (d^(n*2))=d^(n*2))
    (by rw [map_zpow,base]) ez r
  rw [←zpow_natCast,←zpow_mul] at rel
  obtain ⟨j,hj⟩ := invert t inv (tors d) rel
  refine ⟨(trace S a r z)^j,(space P J S b).zpow_mem ?_ j,hj,?_⟩
  · refine ⟨stable S a (·∈P) P.one_mem (fun _ _ => P.mul_mem)
        (fun u hu => P.pow_mem (pres u hu) a) r pz,?_,eigen S h tors order z⟩
    rw [commute S a J comm,jz,map_inv]
  · intro f st fx fd
    have m : trace S a r z ∈ f.ker :=
      stable S a (· ∈ f.ker) f.ker.one_mem (fun _ _ => f.ker.mul_mem)
        (fun u hu => f.ker.pow_mem (show S u ∈ f.ker from st u hu) a) r (vz f fx fd)
    exact f.ker.zpow_mem m j

#print axioms normalize

end
end Proofs.Beal.VariableOrbitFixedAverage
