module

public import Proofs.Beal.VariableOrbitProjectShort
import all Proofs.Beal.VariableOrbitProjectShort
import Mathlib.Tactic

/-! # Both auxiliary residues in the ramified axis sieve -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectAxisResidues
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

open VariableOrbitProjectShort (mutually zeroSum good reduced)
open VariableOrbitProjectCircular (indices twice)
open VariableOrbitProjectSwap (conjugate)
open VariableOrbitProjectWords (single)

private theorem transport {A : Type*} [CommRing A] {n : ℕ} (pos : 0<n)
    {D E H r Y Y' V P : A} (δ₂ : E = D*H) (Veq : E*V=P)
    (h : Y^n=D*r) (h' : Y'^n=E*r) :
    H * (Y*Y'^(n-1)*V)^n = (P*r)^n := by
  have ab : H*Y^n = Y'^n := by rw [h,h',δ₂]; ring
  calc
    _ = (H*Y^n) * (Y'^(n-1)*V)^n := by rw [mul_assoc Y, mul_pow Y]; ring
    _ = (Y' * (Y'^(n-1)*V))^n := by rw [ab,←mul_pow]
    _ = _ := by rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel pos,h',←Veq]; ring

/-- The first power of the doubled circular unit excludes q² dividing a+b. -/
theorem opposite (large : 7≤p) (cop : q.Coprime p) (test : Test q hz)
    {a b t : ℤ} {Y : Ω} (ht : ¬(q:ℤ) ∣ t) (hab : IsCoprime a b)
    (eq : (t:Ω)*quadratic hz a b=Y^q) (sum : (q:ℤ)^2 ∣ a+b) : False := by
  have prod := mutually hab ((dvd_pow_self _ (by decide : 2≠0)).trans sum)
  have odd := hp.out.odd_of_ne_two (by omega)
  let F := Ideal.Quotient.mk (Ideal.span {(q:𝓞 K)^2})
  let δ₂ := delta (hz.pow_of_coprime 2 odd.coprime_two_left)
  obtain ⟨j,_,_,hj,_⟩ := indices hz large odd
  obtain ⟨σ,hs,e,e'⟩ := conjugate hz odd (C:=1) (Y:=Y) (q:=q) (t:=t) (a:=a) (b:=b)
    (by simpa using eq)
  rw [hs] at e'
  obtain ⟨V,hV⟩ := delta_dvd (hz.pow_of_coprime 2 odd.coprime_two_left)
  let w := ι Y * (σ (ι Y))^(q-1) * ι V
  apply single hz test j (n:=1) one_pos hq.out.one_lt w _ (good cop ht prod)
  dsimp only
  rw [hj,pow_one,←Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  have sh : F (ι δ₂)=F (ι δ) * F (ι η) := by rw [←map_mul,←map_mul,←twice hz odd]
  have vm : F (ι δ₂) * F (ι V)=(p : (𝓞 K) ⧸ Ideal.span {(q:𝓞 K)^2})^2 := by
    rw [←map_mul,←map_mul,show δ₂ * V = (p : Ω)^2 from hV.symm,map_pow,map_natCast,map_pow,map_natCast]
  have sum' : F ((a:𝓞 K)+b) = 0 := zeroSum sum
  have r := reduced F sum' e
  have r' := reduced F sum' e'
  simp only [map_one,one_mul] at r r'
  have res := transport hq.out.pos sh vm r r'
  simp only [map_mul,map_pow,map_neg,map_natCast,map_intCast,Int.cast_pow,Int.cast_mul,Int.cast_neg,Int.cast_natCast,w]
  simpa only [F,Int.cast_mul,Int.cast_neg] using res

omit [IsCyclotomicExtension {p} ℚ K] in
/-- The inverse doubled unit excludes q² dividing a−b. -/
theorem equal (large : 7≤p) (test : Test q hz)
    {a b t : ℤ} {Y : Ω} (ht : ¬(q:ℤ) ∣ t) (hab : IsCoprime a b)
    (eq : (t:Ω)*quadratic hz a b=Y^q) (diff : (q:ℤ)^2 ∣ a-b) : False := by
  have odd := hp.out.odd_of_ne_two (by omega)
  have hi := hq.out.one_lt
  obtain ⟨j,_,_,hj,_⟩ := indices hz large odd
  have good' : ¬ (q:ℤ) ∣ t*a^2 := by
    have pr := Nat.prime_iff_prime_int.mp hq.out
    intro dv
    have ha := pr.dvd_of_dvd_pow ((pr.dvd_or_dvd dv).resolve_left ht)
    have hs := (dvd_pow_self _ (by decide : 2≠0)).trans diff
    exact pr.not_isUnit (hab.isUnit_of_dvd' ha ((dvd_sub_right ha).mp hs))
  let U : Ω := ↑((circular hz j)⁻¹)
  have eu : η * U = 1 := by rw [←hj]; exact Units.mul_inv _
  have hd : (q:Ω)^2 ∣ (a:Ω) - b := by
    simpa only [Int.coe_castRingHom,Int.cast_natCast,Int.cast_pow,Int.cast_sub] using
      map_dvd (Int.castRingHom Ω) diff
  have first : (q:Ω)^2 ∣ Y^q - η * ((t*a^2:ℤ):Ω) := by
    rw [←eq,quadratic,Int.cast_mul,Int.cast_pow]
    convert dvd_mul_of_dvd_left hd ((t:Ω)*((δ-3)*(a:Ω)-b)) using 1
    ring
  have scale : η^(q-1) * U^q = U := by
    conv_lhs => rhs; rw [←Nat.sub_add_cancel hq.out.pos,pow_succ]
    rw [←mul_assoc,←mul_pow,eu,one_pow,one_mul]
  have dv : (q:Ω)^2 ∣ η^(q-1)*(U*Y)^q - ((t*a^2:ℤ):Ω) := by
    rw [mul_pow,←mul_assoc,scale]
    have h := dvd_mul_of_dvd_right first U
    rwa [mul_sub,←mul_assoc,mul_comm U η,eu,one_mul] at h
  apply single hz test j (n:=q-1) (by omega) (by omega) (ι (U*Y)) _ good'
  dsimp only
  rw [hj]
  simpa only [map_sub,map_pow,map_mul,map_natCast,map_intCast] using map_dvd ι dv

theorem eliminate (large : 7≤p) (cop : q.Coprime p) (test : Test q hz)
    {a b t : ℤ} {Y : Ω} (ht : ¬(q:ℤ) ∣ t) (hab : IsCoprime a b)
    (eq : (t:Ω)*quadratic hz a b=Y^q) :
    ¬ (q:ℤ)^2 ∣ a+b ∧ ¬ (q:ℤ)^2 ∣ a-b :=
  ⟨opposite hz large cop test ht hab eq, equal hz large test ht hab eq⟩

#print axioms opposite
#print axioms equal
#print axioms eliminate

end
end Proofs.Beal.VariableOrbitProjectAxisResidues
