module

public import Proofs.Beal.VariableOrbitProjectCircular
public import Proofs.Beal.VariableOrbitRaySlopeCharacter
import Mathlib.Tactic

/-! # Transport by doubling on the embedded real field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectSwap
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableRealFactor VariableUnits
open VariableOrbitRayUnitTransfer (Test)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] {z : K} (hz : IsPrimitiveRoot z p)
variable [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
local notation "δ" => delta hz
local notation "η" => (4-δ)
local notation "Ω" => O K
local notation "ι" => embed K

open VariableOrbitRaySlopeCharacter (aut root)

theorem swap (odd : Odd p) :
    ∃ σ : 𝓞 K ≃+* 𝓞 K,
      σ (ι δ)=ι (delta (hz.pow_of_coprime 2 odd.coprime_two_left)) := by
  let u := ZMod.unitOfCoprime 2 odd.coprime_two_left
  have h2 : (u : ZMod p).val=2 := by
    change ((2:ℕ):ZMod p).val=2
    exact ZMod.val_natCast_of_lt (hp.out.two_le.lt_of_ne (by obtain ⟨j,hj⟩ := odd; omega))
  refine ⟨RingOfIntegers.mapRingEquiv (aut K u),RingOfIntegers.ext ?_⟩
  change aut K u (algebraMap Ω K δ) =
    algebraMap Ω K (delta (hz.pow_of_coprime 2 odd.coprime_two_left))
  rw [map_delta,map_delta,map_sub,map_add,map_ofNat,map_inv₀,root hz u,h2]

omit hq in
/-- Retain the rational scalar when passing to the second conjugate. -/
theorem conjugate (odd : Odd p) {t a b : ℤ} {C Y : Ω}
    (eq : (t:Ω)*quadratic hz a b=C*Y^q) :
    ∃ σ : 𝓞 K ≃+* 𝓞 K, σ (ι δ)=ι (delta (hz.pow_of_coprime 2 odd.coprime_two_left)) ∧
      (t:𝓞 K)*(((a:𝓞 K)+b)^2 - ι δ * ((a:𝓞 K)*b)) = ι C*(ι Y)^q ∧
      (t:𝓞 K)*(((a:𝓞 K)+b)^2 - σ (ι δ) * ((a:𝓞 K)*b)) = σ (ι C)*(σ (ι Y))^q := by
  obtain ⟨σ,hs⟩ := swap hz odd
  refine ⟨σ,hs,?_,?_⟩
  · simpa only [quadratic,map_mul,map_add,map_sub,map_intCast,map_pow] using congrArg ι eq
  simpa only [quadratic,map_mul,map_add,map_sub,map_intCast,map_pow] using congrArg σ (congrArg ι eq)

/-- An integral denominator-clearing identity, valid even in the quotient modulo q². -/
theorem transport {A : Type*} [CommRing A] {n : ℕ} (pos : 0<n)
    {D E H H' U r Y Y' V P : A} (δ₂ : E=D*H) (unit : H*U=1)
    (Veq : E*V=P) (h : H*Y^n=D*r) (h' : H'*Y'^n=E*r) :
    (H^3*(H*H')^(n-1)) * (Y*(U*Y'^(n-1)*V))^n = (P*r)^n := by
  have ab : H^3*Y^n = (H*H') * Y'^n := by
    rw [δ₂] at h'
    linear_combination H^2*h - H*h'
  have plus : n-1+1=n := Nat.sub_add_cancel pos
  have raise : H*H' * (H*H')^(n-1)=(H*H')^n := by rw [←pow_succ',plus]
  calc
    _ = H^3*Y^n * (H*H')^(n-1) * (U*Y'^(n-1)*V)^n := by rw [mul_pow Y]; ring
    _ = ((H*H')*Y'*(U*Y'^(n-1)*V))^n := by
      rw [ab, mul_pow _ (U*Y'^(n-1)*V),mul_pow (H*H') Y',←raise]
      ring
    _ = ((H*U) * (H' * (Y'^(n-1) * Y')) * V)^n := by congr 1; ring
    _ = _ := by rw [unit,one_mul,←pow_succ,plus,h',←Veq]; ring

#print axioms swap
#print axioms conjugate
#print axioms transport

end
end Proofs.Beal.VariableOrbitProjectSwap
