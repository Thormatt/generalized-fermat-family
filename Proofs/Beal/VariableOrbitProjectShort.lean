module

public import Proofs.Beal.VariableOrbitProjectSwap
import Mathlib.Tactic

/-! # The two short-word exclusions for the quadratic factor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectShort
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

open VariableOrbitProjectCircular (indices twice axis)
open VariableOrbitProjectSwap (conjugate transport)

private theorem reduced {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {a b t : ℤ} {D H Y : A} {n : ℕ} (sum : f ((a:A)+b)=0)
    (eq : (t:A)*(((a:A)+b)^2 - D*((a:A)*b))=H*Y^n) :
    f H*(f Y)^n=f D*((-(t*(a*b)):ℤ):B) := by
  rw [←map_pow,←map_mul,←eq,map_mul,map_sub,map_pow,sum]
  simp only [map_mul,map_intCast,Int.cast_neg,Int.cast_mul]
  ring

private theorem zeroSum {A : Type*} [CommRing A] {a b : ℤ} {m : ℕ}
    (sum : (m:ℤ)^2 ∣ a+b) :
    Ideal.Quotient.mk (Ideal.span {(m:A)^2}) ((a:A)+b) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [Ideal.mem_span_singleton]
  simpa only [Int.coe_castRingHom, Int.cast_natCast, Int.cast_pow, Int.cast_add] using
    map_dvd (Int.castRingHom A) sum

omit hp in
private theorem good {t a b : ℤ} (cop : q.Coprime p)
    (ht : ¬(q:ℤ) ∣ t) (prod : ¬(q:ℤ) ∣ a*b) :
    ¬(q:ℤ) ∣ ((p:ℤ)^2 * (-(t*(a*b))))^q := by
  have prime := Nat.prime_iff_prime_int.mp hq.out
  intro dvd
  rcases prime.dvd_or_dvd (prime.dvd_of_dvd_pow dvd) with d|d
  · exact (hq.out.coprime_iff_not_dvd.mp cop) (Int.natCast_dvd_natCast.mp
      (prime.dvd_of_dvd_pow d))
  exact (prime.dvd_or_dvd (dvd_neg.mp d)).elim ht prod

theorem diagonal (large : 7≤p) (high : 5≤q) (cop : q.Coprime p) (test : Test q hz)
    {a b t : ℤ} {Y : Ω} (ht : ¬(q:ℤ) ∣ t) (prod : ¬(q:ℤ) ∣ a*b)
    (eq : (t:Ω)*quadratic hz a b=η*Y^q) (sum : (q:ℤ)^2 ∣ a+b) : False := by
  have odd := hp.out.odd_of_ne_two (by omega)
  let F := Ideal.Quotient.mk (Ideal.span {(q:𝓞 K)^2})
  let δ₂ := delta (hz.pow_of_coprime 2 odd.coprime_two_left)
  obtain ⟨j,k,diff,hj,hk⟩ := indices hz large odd
  obtain ⟨σ,hs,e,e'⟩ := conjugate hz odd eq
  have ht' : σ (ι η) = ι (4-δ₂) := by
    rw [map_sub,map_ofNat,map_sub,map_ofNat,hs,map_sub,map_ofNat]
  rw [hs,ht'] at e'
  let U : Ω := ↑((circular hz j)⁻¹)
  have eu : η * U = 1 := by rw [←hj]; exact Units.mul_inv _
  obtain ⟨V,hV⟩ := delta_dvd (hz.pow_of_coprime 2 odd.coprime_two_left)
  let w := ι Y * (ι U * (σ (ι Y))^(q-1) * ι V)
  apply VariableOrbitProjectWords.pair hz test (by omega) j k diff w _ (good cop ht prod)
  dsimp only
  rw [hj,hk,←Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  have sh : F (ι δ₂)=F (ι δ) * F (ι η) := by rw [←map_mul,←map_mul,←twice hz odd]
  have un : F (ι η) * F (ι U)=1 := by rw [←map_mul,←map_mul,eu,map_one,map_one]
  have vm : F (ι δ₂) * F (ι V)=(p : (𝓞 K) ⧸ Ideal.span {(q:𝓞 K)^2})^2 := by
    rw [←map_mul,←map_mul,show δ₂ * V = (p : Ω)^2 from hV.symm,map_pow,map_natCast,map_pow,map_natCast]
  have sum' : F ((a:𝓞 K)+b) = 0 := zeroSum sum
  have res := transport hq.out.pos sh un vm (reduced F sum' e) (reduced F sum' e')
  simp only [map_mul,map_pow,map_neg,map_natCast,map_intCast,Int.cast_pow,Int.cast_mul,Int.cast_neg,Int.cast_natCast,w]
  simpa only [F,Int.cast_mul,Int.cast_neg] using res

private theorem mutually {a b : ℤ} (hab : IsCoprime a b)
    (sum : (q:ℤ) ∣ a+b) (prod : (q:ℤ) ∣ a*b) : False := by
  have prime := Nat.prime_iff_prime_int.mp hq.out
  apply prime.not_isUnit
  rcases prime.dvd_or_dvd prod with ha|hb
  · exact hab.isUnit_of_dvd' ha ((dvd_add_right ha).mp sum)
  exact hab.isUnit_of_dvd' ((dvd_add_left hb).mp sum) hb

/-- Both auxiliary residues are impossible. The scalar t may include any p-power. -/
theorem eliminate (hp7 : 7≤p) (hq5 : 5≤q) (cop : q.Coprime p) (test : Test q hz)
    {a b t : ℤ} {Y : Ω} (hab : IsCoprime a b) (ht : ¬(q:ℤ) ∣ t)
    (eq : (t:Ω)*quadratic hz a b=η*Y^q) :
    ¬(q:ℤ)^2 ∣ a*b ∧ ¬(q:ℤ)^2 ∣ a+b := by
  have one := dvd_pow_self (q:ℤ) (by decide : 2≠0)
  refine ⟨fun h => axis hz hp7 test ht (fun s => mutually hab s (one.trans h)) eq h, ?_⟩
  exact fun h => diagonal hz hp7 hq5 cop test ht (mutually hab (one.trans h)) eq h

#print axioms diagonal
#print axioms eliminate

end
end Proofs.Beal.VariableOrbitProjectShort
