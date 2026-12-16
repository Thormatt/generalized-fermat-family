module

public import Proofs.Beal.VariableOrbitRayCommon
import all Proofs.Beal.VariableNumerators
import all Proofs.Beal.VariableParameters
import Mathlib.Tactic

/-! # The leading scalar of an axis pair

Read the ordinate of the reference point and both abscissae from
any representing parameters. The moment of index zero then forces
the same prime-field scalar for every such pair.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayParamAxis
open NumberField VariableRealFactor VariableSubstitution VariableCusp
open VariableOrbitRayCommon (part lead scalar decomposition)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

variable {R E k L : Type*} [CommRing R] [Field E] [Field k] [Field L]
    {π : R →+* E} {ι : R →+* k} {φ : L →+* k} {x t t₀ r : R} {S : R → R}
    {p q g : ℕ} {a b u ε : ℤ}

theorem abscissa {A B : L} {X : R} (hι : Function.Injective ι)
    (h : Represents q ι φ x S t (some (A,B))) (eq : φ A = ι X) :
    (X-x)*t^2=1 := by
  obtain ⟨nt,hx,_⟩ := h
  have n := (map_ne_zero_iff _ hι).mpr nt
  rw [eq,pointX] at hx
  apply hι
  rw [map_mul,map_sub,map_pow,map_one,hx,add_sub_cancel_left,one_div,
    inv_mul_cancel₀ (pow_ne_zero _ n)]

variable [hq : Fact q.Prime] [CharP E q]

theorem formula (p : ℕ) (hs : a+b=u^q) (hre : (q:ℤ) ∣ a-b-ε*u^q)
    {U : R} (inv : (u:R)*U=1) :
    (ε:E)*π ((part q (a*b):R)*U^(2*q)) =
      (ZMod.castHom (dvd_refl q) E) (scalar p q .axis a b) := by
  have hU : (u:E)*π U=1 := by rw [←map_intCast π,←map_mul,inv,map_one]
  have nu : (u:E) ≠ 0 := left_ne_zero_of_mul (hU ▸ one_ne_zero)
  have e := (CharP.intCast_eq_zero_iff E q _).mpr hre
  rw [Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_pow,sub_eq_zero] at e
  have s : (a:E)+b=(u:E)^q := by rw [←Int.cast_add,hs,Int.cast_pow]
  rw [map_mul,map_intCast,map_pow,eq_inv_of_mul_eq_one_right hU,scalar,lead,
    map_div₀,map_mul,map_sub,map_intCast,map_intCast,map_intCast,map_pow,map_add,
    map_intCast,map_intCast,s,e,pow_mul',inv_pow]
  field_simp

variable {K : Type*} [Field K] [NumberField K] [IsCMField K] [hp : Fact p.Prime]
    {z : K} {hz : IsPrimitiveRoot z p} {y : O K}

omit [IsCMField K] in
private theorem root (ρ : O K →+* R) {U : R}
    (hn : a*b ≠ 0) (h : Axis hz q a b u y) (inv : (u:R)*U=1) :
    (ρ y * U^2)^q = 1 - ρ (delta hz)*(q:R)^(Branch.axis.depth q a b+1)*
      ((part q (a*b):R)*U^(2*q)) := by
  have ne := hq.out.ne_one
  have fin : FiniteMultiplicity (q:ℤ) (a*b) := Int.finiteMultiplicity_iff.mpr ⟨by simpa,hn⟩
  have hm := fin.pow_dvd_iff_le_multiplicity.mp h.2.1
  have e : Branch.axis.depth q a b + 1 = multiplicity (q:ℤ) (a*b) := by
    simp only [Branch.depth];omega
  have d : ((a*b:ℤ):R)=(q:R)^(Branch.axis.depth q a b+1)*(part q (a*b):R) := by
    rw [e,←Int.cast_natCast,←Int.cast_pow,←Int.cast_mul,decomposition]
  have eq : ρ y ^ q = ((a:R)+b)^2 - ρ (delta hz)*((a*b:ℤ):R) := by
    rw [←map_pow,←h.2.2.2.2.1]
    simp only [quadratic,map_sub,map_add,map_pow,map_mul,map_intCast,Int.cast_mul]
  rw [←Int.cast_add,h.2.2.2.1,Int.cast_pow,d] at eq
  rw [mul_pow,eq,←pow_mul,←pow_mul,Nat.mul_comm q 2]
  linear_combination (congrArg (fun z : R => z^(2*q)) inv)

variable [CharZero k] [IsDomain R] [CharZero R] [IsAdicComplete (Ideal.span {(q:R)}) R]

theorem axis (hg : 2*g+1=q) (hgpos : 0<g) (hpq : q ≠ p)
    (surj : Function.Surjective π) (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r)
    (ρ : O K →+* R) (hι : Function.Injective ι) (φ : F K →+* k)
    (compat : ∀ y : O K, φ (y:F K) = ι (ρ y)) (hr : ∀ t, (q:R) ∣ S t - 1)
    (hn : a*b ≠ 0) (h : Axis hz q a b u y) (he : ε^2=1)
    (hre : (q:ℤ) ∣ a-b-ε*u^q) {l : E}
    (pair : Pair q g π ι φ x S (axisTarget g (π (ρ (delta hz))) (π x))
      (some (D hz*(y:F K)/(u:F K)^2, (D hz)^((q-1)/2+1)*((a:F K)-b)/(2*(u:F K)^q)))
      (some (D hz, (ε:F K)*(D hz)^((q-1)/2+1)/2)) t t₀ r (Branch.axis.depth q a b) l) :
    l=(ZMod.castHom (dvd_refl q) E) (scalar p q .axis a b) := by
  obtain ⟨U,hu,_,iu⟩ := int_inverse surj ker ι h.2.2.1
  let δ := ρ (delta hz)
  have hD : φ (D hz)=ι δ := compat _
  have xa := abscissa hι pair.point (X:=δ*(ρ y*U^2)) (by
    rw [map_div₀,map_mul,hD,compat,map_pow,map_intCast]
    simp only [map_mul,map_pow,iu,div_eq_mul_inv,inv_pow,mul_assoc])
  have x₀ := abscissa hι pair.point₀ hD
  have e₀ : (π δ-π x)*(π t₀)^2=1 := by
    simpa only [map_mul,map_sub,map_pow,map_one] using congrArg π x₀
  have n₀ : π t₀ ≠ 0 := fun e => by rw [e,zero_pow (by decide : 2≠0),mul_zero] at e₀; exact zero_ne_one e₀
  have f : (ε:R)*δ^(g+1)*t₀^q=2*S t₀ := by
    obtain ⟨nt,_,ey⟩ := pair.point₀
    have nt' := (map_ne_zero_iff _ hι).mpr nt
    rw [pointY,map_div₀,map_mul,map_pow,hD,map_intCast,map_ofNat,
      show (q-1)/2=g by omega,div_eq_div_iff (by norm_num) (pow_ne_zero _ nt')] at ey
    apply hι
    rw [map_mul,map_mul,map_pow,map_pow,map_intCast,map_mul,map_ofNat,ey,mul_comm]
  have e : (ε:E)*π δ^(g+1)*π t₀^q=2 := by
    simpa only [map_mul,map_pow,map_intCast,map_ofNat,VariableOrbitRayCommon.one ker hr,
      mul_one] using congrArg π f
  obtain ⟨r',diff,rr⟩ := parameter_difference hg surj ker (root ρ hn h hu)
    xa x₀ (VariableOrbitRayCommon.common pair) n₀
  have er : r'=r := mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.out.ne_zero))
    (diff.symm.trans pair.difference)
  rw [er] at rr
  have nd := away_delta_residue hz hpq ρ π
  have a₀ := axis_moments hg hgpos nd (show (ε:E)^2=1 by rw [←Int.cast_pow,he,Int.cast_one])
    e e₀ rr 0 hgpos
  have dx := left_ne_zero_of_mul (e₀ ▸ one_ne_zero)
  rw [←formula (π:=π) p h.2.2.2.1 hre hu]
  exact mul_right_cancel₀ (show axisTarget g (π δ) (π x) 0≠0 from
    div_ne_zero (pow_ne_zero _ dx) (pow_ne_zero _ nd)) ((pair.moments 0 hgpos).symm.trans a₀)

#print axioms formula
#print axioms axis
end
end Proofs.Beal.VariableOrbitRayParamAxis
