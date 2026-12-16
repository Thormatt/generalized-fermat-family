module

public import Proofs.Beal.VariableOrbitRaySlopeStabilizer
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # The order-five stabilizer at conductor 241 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySlopeCharacter
open NumberField IsCyclotomicExtension.Rat VariableClassAction
open VariableQuotient (j)
open VariableOrbitRayQuotientClass (Fixed Eigen)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

section General

variable {p q : ℕ} [NeZero p] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K]

def aut : (ZMod p)ˣ →* (K ≃+* K) where
  toFun u := ((galEquivZMod p K).symm u).toRingEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' u v := by rw [map_mul]; rfl

variable {K}

theorem root {z : K} (hz : IsPrimitiveRoot z p) (u : (ZMod p)ˣ) :
    aut K u z = z^(u:ZMod p).val := by
  change (galEquivZMod p K).symm u z = _
  rw [galEquivZMod_apply_of_pow_eq p K _ hz.pow_eq_one,MulEquiv.apply_symm_apply]

theorem power [IsCMField K] {d k : ℕ} {u : (ZMod p)ˣ}
    (eig : Eigen q (aut K u) d) (period : (d:ZMod q)^k=1) :
    Fixed q (aut K (u^k)) := by
  rw [map_pow]
  exact VariableOrbitRaySlopeStabilizer.fixed eig period

/-- The character and its inverse have the same kernel. -/
theorem kernel [IsCMField K] [NeZero q] (χ : (ZMod p)ˣ →* (ZMod q)ˣ) {u : (ZMod p)ˣ}
    (kill : χ u=1)
    (eig : ∀ x : ClassGroup (𝓞 K), x^q=1 → action K (j K).toRingEquiv x=x⁻¹ →
      action K (aut K u) x = x^(χ u:ZMod q).val ∨
      action K (aut K u) x = x^((↑((χ u)⁻¹)):ZMod q).val) :
    Fixed q (aut K u) := by
  intro x hx inv
  have h : x^(1:ZMod q).val=x := by
    have a : (1:ZMod q).val ≡ 1 [MOD q] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [ZMod.natCast_zmod_val,Nat.cast_one])
    rw [pow_eq_pow_of_modEq a hx,pow_one]
  simpa only [kill,inv_one,Units.val_one,h,or_self] using eig x hx inv

end General

def seven : (ZMod 241)ˣ := ⟨7,69,by decide,by decide⟩
def ninetyOne : (ZMod 241)ˣ := ⟨91,98,by decide,by decide⟩
def theta : (ZMod 2359873)ˣ := ⟨590657,125917,by decide,by decide⟩

theorem step : seven^48=ninetyOne := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  decide

theorem order_seven : orderOf seven=240 := by
  rw [←orderOf_units]
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  intro p hp dv
  rw [show 240=2^4*(3*5) by decide] at dv
  rcases hp.dvd_mul.mp dv with h|h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
    decide
  rcases hp.dvd_mul.mp h with h3|h5
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
    decide
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
  decide

theorem order_theta : orderOf theta=48 := by
  rw [←orderOf_units]
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  intro p hp dv
  rw [show 48=2^4*3 by decide] at dv
  rcases hp.dvd_mul.mp dv with h|h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
    decide
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
  decide

theorem order_ninetyOne : orderOf ninetyOne=5 := by
  rw [←step,orderOf_pow,order_seven]
  decide

theorem generates (u : (ZMod 241)ˣ) : u ∈ Subgroup.zpowers seven := by
  let _ : Fact (Nat.Prime 241) := ⟨by decide⟩
  have e := Subgroup.eq_top_of_card_eq (Subgroup.zpowers seven)
    (by rw [Nat.card_zpowers,order_seven,Nat.card_units,Nat.card_zmod])
  rw [e]
  exact Subgroup.mem_top _

def character : (ZMod 241)ˣ →* (ZMod 2359873)ˣ :=
  monoidHomOfForallMemZpowers generates (g':=theta) (by rw [order_seven,order_theta]; decide)

theorem generator : character seven=theta :=
  monoidHomOfForallMemZpowers_apply_gen _ _

theorem character_ker : character.ker = Subgroup.zpowers ninetyOne := by
  ext u
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (generates u)
  change character (seven^n) = 1 ↔ seven^n ∈ Subgroup.zpowers ninetyOne
  rw [map_pow,generator,←orderOf_dvd_iff_pow_eq_one,order_theta]
  constructor
  · rintro ⟨k,rfl⟩
    rw [pow_mul,step]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  intro h
  obtain ⟨k,e⟩ := mem_powers_iff_mem_zpowers.mpr h
  change ninetyOne^k = seven^n at e
  have eq : character (seven^n) = 1 := by
    rw [←e,←step,map_pow,map_pow,generator,←order_theta,pow_orderOf_eq_one,one_pow]
  rw [map_pow,generator,←orderOf_dvd_iff_pow_eq_one,order_theta] at eq
  exact eq

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {241} ℚ K]
    [IsCMField K]
    (hyp : ∀ x : ClassGroup (𝓞 K), x^2359873=1 → action K (j K).toRingEquiv x=x⁻¹ →
      action K (aut K seven) x=x^590657 ∨ action K (aut K seven) x=x^125917)

include hyp in
theorem fixed241 : Fixed 2359873 (aut K ninetyOne) := by
  rw [←step,map_pow]
  apply VariableOrbitRaySlopeStabilizer.pointwise
  intro x hx inv
  rcases hyp x hx inv with e|e
  · exact ⟨590657,e,by decide⟩
  exact ⟨125917,e,by decide⟩

include hyp in
theorem kernel241 (u : (ZMod 241)ˣ) (eq : character u=1) :
    Fixed 2359873 (aut K u) := by
  have h : u ∈ character.ker := eq
  rw [character_ker] at h
  obtain ⟨n,e⟩ := mem_powers_iff_mem_zpowers.mpr h
  change ninetyOne^n=u at e
  rw [←e]
  exact power (fixed241 hyp).eigen (by rw [Nat.cast_one,one_pow])

theorem at241 {z : K} (hz : IsPrimitiveRoot z 241)
    (h : ∀ x : ClassGroup (𝓞 K), x^2359873=1 → action K (j K).toRingEquiv x=x⁻¹ →
      action K (aut K seven) x=x^590657 ∨ action K (aut K seven) x=x^125917) :
    ∃ σ : K ≃+* K, σ z=z^91 ∧ Fixed 2359873 σ :=
  ⟨aut K ninetyOne,root hz ninetyOne,fixed241 h⟩

#print axioms root
#print axioms power
#print axioms kernel
#print axioms order_theta
#print axioms order_ninetyOne
#print axioms character_ker
#print axioms fixed241
#print axioms kernel241
#print axioms at241
end
end Proofs.Beal.VariableOrbitRaySlopeCharacter
