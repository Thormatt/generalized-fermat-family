module

public import Proofs.Beal.VariableOrbitShiftPrimary
public import Proofs.Beal.VariableSlopeSieve
import Mathlib.Tactic

/-! # Scale the real virtual element on the axis and positive diagonal

At conductor exponent e the scale p^(2k) contributes (p−1)k to the
δ-exponent. With (p−1)k+e divisible by q, the product stays virtual.
No generator for the ideal root is chosen. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftExtract
open NumberField VariableRealFactor VariableRealUnit
open VariableOrbitRayAuxDirect (Virtual virtual twist)
open VariableOrbitShiftPrimary (AtFactor Tests)
open VariableScalarLift (EqualException)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {B : Type*} [Field B] [NumberField B] [IsCMField B] {v : B}
    (hv : IsPrimitiveRoot v p) (odd : Odd p) (cop : q.Coprime p)
    {a b c : ℤ} {e k m : ℕ}
    (hab : IsCoprime a b) (he : a^p+b^p=c^q)
    (cases : e=0 ∨ e=1) (ram : e=1 ↔ (p:ℤ) ∣ a+b)
    (idx : (p-1)*k+e=q*m)
local notation "Ω" => O B

include hv odd hab he cases ram idx
omit hq in
theorem scaled : ∃ u : Ω, Virtual q u ∧ (p:Ω)^(2*k)*quadratic hv a b = u := by
  obtain ⟨u,hu,hQ⟩ := virtual hv odd hab he cases ram
  obtain ⟨w,hw⟩ := ramification_scale hv
  refine ⟨_,twist hu (w^k) ((delta hv)^m),?_⟩
  rw [hQ,pow_mul,←hw,mul_pow,←pow_mul,Units.val_pow_eq_pow_val,←pow_mul,
    Nat.mul_comm m q,←idx,pow_add]
  ring

include cop
theorem extract {H : Ω} (test : AtFactor hv q H) (unit : IsUnit H)
    {r : ℤ} (nr : ¬ (q:ℤ) ∣ r)
    (congr : (q:Ω)^2 ∣ quadratic hv a b - H*(r:Ω)) :
    ∃ y : Ω, (p:Ω)^(2*k)*quadratic hv a b = H*y^q := by
  obtain ⟨u,hu,eq⟩ := scaled hv odd hab he cases ram idx
  obtain ⟨w,rfl⟩ := unit
  have hu' : Virtual q (((w⁻¹:Ωˣ):Ω)*u) := by simpa using twist hu w⁻¹ 1
  have eq' : (p:Ω)^(2*k)*quadratic hv a b = (w:Ω)*(((w⁻¹:Ωˣ):Ω)*u) := by
    rw [eq,←mul_assoc,Units.mul_inv,one_mul]
  have good : ¬ (q:ℤ) ∣ (p:ℤ)^(2*k)*r := by
    intro h
    have prime := Nat.prime_iff_prime_int.mp hq.out
    exact prime.not_isUnit (cop.isCoprime.isUnit_of_dvd' dvd_rfl
      (prime.dvd_of_dvd_pow ((prime.dvd_or_dvd h).resolve_right nr)))
  have dv : (q:Ω)^2 ∣ ((w⁻¹:Ωˣ):Ω)*u - (((p:ℤ)^(2*k)*r:ℤ):Ω) := by
    rw [←eq,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    convert dvd_mul_of_dvd_right congr (((w⁻¹:Ωˣ):Ω) * (p:Ω)^(2*k)) using 1
    rw [mul_sub,mul_left_comm _ (w:Ω),←mul_assoc,←mul_assoc,←mul_assoc,
      Units.mul_inv,one_mul]
  obtain ⟨y,hy⟩ := test _ hu' _ good dv hab _ eq'
  exact ⟨y,by rw [←hy,eq']⟩

theorem axis (checks : Tests hv q) (depth : (q:ℤ)^2 ∣ a*b) :
    ∃ y : Ω, (p:Ω)^(2*k)*quadratic hv a b = y^q := by
  have hcop : IsCoprime (a+b) (a*b) := IsCoprime.mul_right
    (by simpa using hab.symm.mul_add_left_left 1) (by simpa using hab.add_mul_left_left 1)
  have good : ¬ (q:ℤ) ∣ (a+b)^2 := by
    have pr := Nat.prime_iff_prime_int.mp hq.out
    intro h
    exact pr.not_isUnit (hcop.isUnit_of_dvd' (pr.dvd_of_dvd_pow h)
      ((dvd_pow_self _ (by decide : 2≠0)).trans depth))
  suffices ∃ y : Ω, (p:Ω)^(2*k)*quadratic hv a b = 1*y^q by simpa using this
  apply extract hv odd cop hab he cases ram idx (checks.axis hv) isUnit_one good
  rw [one_mul,quadratic,Int.cast_pow,Int.cast_add,sub_right_comm,sub_self,zero_sub]
  have dv := map_dvd (Int.castRingHom Ω) depth
  simp only [Int.coe_castRingHom,Int.cast_pow,Int.cast_mul,Int.cast_natCast] at dv
  exact dvd_neg.mpr (dvd_mul_of_dvd_right dv _)

theorem equal (checks : Tests hv q) (depth : (q:ℤ)^2 ∣ a-b)
    (ex : EqualException p q e) :
    ∃ y : Ω, (p:Ω)^(2*k)*quadratic hv a b = (4-delta hv)*y^q := by
  have good : ¬ (q:ℤ) ∣ a^2 := by
    have pr := Nat.prime_iff_prime_int.mp hq.out
    intro h
    have ha := pr.dvd_of_dvd_pow h
    have hs := (dvd_pow_self _ (by decide : 2≠0)).trans depth
    exact pr.not_isUnit (hab.isUnit_of_dvd' ha ((dvd_sub_right ha).mp hs))
  apply extract hv odd cop hab he cases ram idx (checks.equal e cases ex)
    (VariableSlopeSieve.equal_unit hv odd) good
  have dv := map_dvd (Int.castRingHom Ω) depth
  simp only [Int.coe_castRingHom,Int.cast_pow,Int.cast_sub,Int.cast_natCast] at dv
  rw [quadratic,Int.cast_pow]
  convert dvd_mul_of_dvd_left dv ((delta hv-3)*(a:Ω)-(b:Ω)) using 1
  ring

#print axioms scaled
#print axioms extract
#print axioms axis
#print axioms equal
end
end Proofs.Beal.VariableOrbitShiftExtract
