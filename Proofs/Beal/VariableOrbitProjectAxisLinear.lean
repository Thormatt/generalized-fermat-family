module

public import Proofs.Beal.VariableOrbitProjectScaled
public import Proofs.Beal.VariableOrbitJacobiEnter
import all Proofs.Beal.VariableQuotient
import Mathlib.Tactic

/-! # A linear power from the signed and ramified real factors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectAxisLinear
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

open VariableOrbitRayQuotientAction (X)
open VariableQuotient (linear_ne NoInvertedClasses)

structure Data (p q k : ℕ) (a b : ℤ) {K : Type*} [Field K] (z : K) : Prop where
  ha : a ≠ 0
  hb : b ≠ 0
  ne : (a:K)+b*z ≠ 0
  power : ∃ w : K, (p:K)^k*((a:K)+b*z)=w^q

omit hq [IsCyclotomicExtension {p} ℚ K] in
/-- No choice of square root is needed since q is odd. -/
theorem linear (op : Odd p) (oq : Odd q) (cop : q.Coprime p)
    {a b c : ℤ} (he : a^p+b^p=c^q) (hc : c≠0)
    (signed : ∃ v : K, X a b z=v^q)
    {k : ℕ} {Y : Ω} (eq : (p:Ω)^(2*k)*quadratic hz a b=Y^q) :
    ∃ w : K, (p:K)^k*((a:K)+b*z)=w^q := by
  have za := linear_ne op hz he hc
  have zb := linear_ne op hz ((add_comm _ _).trans he) hc
  have nz := hz.ne_zero hp.out.ne_zero
  obtain ⟨u,hu⟩ := VariableQuotient.extract cop (y:=1) nz
    (by rw [hz.pow_eq_one,one_pow])
  obtain ⟨v,hv⟩ := signed
  let f := algebraMap Ω K
  have scale := congrArg f eq
  rw [map_mul,map_pow,map_natCast,map_pow] at scale
  apply VariableQuotient.extract oq.coprime_two_right (y:=u*v*f Y)
    (mul_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)) za)
  rw [mul_pow (u*v),mul_pow u,←hu,←hv,←scale,X]
  dsimp only [f]
  rw [quadratic,map_sub,map_pow,map_add,map_mul,map_delta,map_mul,
    map_intCast,map_intCast,mul_comm 2 k,pow_mul]
  field_simp
  ring

theorem prepare (op : Odd p) (oq : Odd q) (cop : q.Coprime p)
    (signed : ∀ {a b c : ℤ}, Int.gcd (Int.gcd a b) c=1 → a^p+b^p=c^q → c≠0 →
      ∃ v : K, X a b z=v^q)
    {k m : ℕ} (idx : (p-1)*k+1=q*m)
    {a b u : ℤ} {Y : Ω}
    (hab : IsCoprime a b) (hs : a+b=(p:ℤ)^(q-1)*u^q) (ne : a+b≠0)
    (eq : (p:Ω)^(2*k)*quadratic hz a b=Y^q) :
    Data p q k a b z := by
  have prime := Nat.prime_iff_prime_int.mp hp.out
  have dv : (p:ℤ) ∣ a+b := by
    rw [hs]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.sub_pos_of_lt hq.out.one_lt).ne') _
  have ha : a≠0 := by
    intro h
    rw [h,zero_add] at dv
    exact prime.not_isUnit (hab.isUnit_of_dvd' (h.symm ▸ dvd_zero _) dv)
  have hb : b≠0 := by
    intro h
    rw [h,add_zero] at dv
    exact prime.not_isUnit (hab.isUnit_of_dvd' dv (h.symm ▸ dvd_zero _))
  obtain ⟨c,hg,he,hc⟩ := VariableOrbitProjectScaled.recover hz op oq idx isUnit_one hab hs ne
    (Y:=Y) (by simpa using eq)
  exact ⟨ha,hb,linear_ne op hz he hc,linear hz op oq cop he hc (signed hg he hc) eq⟩

theorem of_classes (op : Odd p) (oq : Odd q) (cop : q.Coprime p)
    (classes : NoInvertedClasses q K)
    {k m : ℕ} (idx : (p-1)*k+1=q*m)
    {a b u : ℤ} {Y : Ω}
    (hab : IsCoprime a b) (hs : a+b=(p:ℤ)^(q-1)*u^q) (ne : a+b≠0)
    (eq : (p:Ω)^(2*k)*quadratic hz a b=Y^q) :
    Data p q k a b z :=
  prepare hz op oq cop (VariableQuotient.quotient_power op oq cop hz classes)
    idx hab hs ne eq

theorem of_certificate (hp' : 2<p) (oq : Odd q) (cop : q.Coprime p)
    {L : ℕ → ℕ} (base : VariableOrbitJacobiLinear.Certificate q (-1:(ZMod p)ˣ) L)
    {k m : ℕ} (idx : (p-1)*k+1=q*m)
    {a b u : ℤ} {Y : Ω}
    (hab : IsCoprime a b) (hs : a+b=(p:ℤ)^(q-1)*u^q) (ne : a+b≠0)
    (eq : (p:Ω)^(2*k)*quadratic hz a b=Y^q) :
    Data p q k a b z :=
  prepare hz (hp.out.odd_of_ne_two hp'.ne') oq cop
    (VariableOrbitJacobiExtract.power hz hp' oq cop base) idx hab hs ne eq

#print axioms linear
#print axioms prepare
#print axioms of_classes
#print axioms of_certificate

end
end Proofs.Beal.VariableOrbitProjectAxisLinear
