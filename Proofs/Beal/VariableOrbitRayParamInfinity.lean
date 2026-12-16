module

public import Proofs.Beal.VariableOrbitRayCommon
import Mathlib.Tactic

/-! # The leading scalar at either point over infinity

The ordinate n/(w u^q) gives n·r^q=w·lead(u)^q in the residue field.
The prime-field solution is unique even if the local residue field is
enlarged. No choice of inverse or of a q-th root in that field enters.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayParamInfinity
open VariableCusp (Pair Branch depth_of_sum infinityTarget pointY)
open VariableOrbitRayCommon (part lead decomposition)
noncomputable section
set_option maxHeartbeats 1200000

variable {R E k L : Type*} [CommRing R] [Field E] [Field k] [Field L]
    {π : R →+* E} {ι : R →+* k} {φ : L →+* k} {x t t₀ r : R} {S : R → R}
    {q g : ℕ} {a b c n u w : ℤ} {A B : L} {l : E}
    [hq : Fact q.Prime] [CharP E q]

theorem unique (hn : ¬(q:ℤ) ∣ n)
    (e : (n:E)*l^q=(w:E)*(part q u:E)^q) :
    l = (ZMod.castHom (dvd_refl q) E) ((w:ZMod q)*lead q u/n) := by
  have d := mt (CharP.intCast_eq_zero_iff E q n).mp hn
  have s : (part q u:E)^q=(part q u:E) := by rw [←frobenius_def,map_intCast]
  apply (frobenius E q).injective
  rw [frobenius_def,frobenius_def,←map_pow,ZMod.pow_card,lead,map_div₀,map_mul,
    map_intCast,map_intCast,map_intCast,eq_div_iff d,mul_comm,e,s]

variable [CharZero k] [IsDomain R] [CharZero R]

theorem infinity (hgpos : 0<g) (ker : ∀ r, π r=0 ↔ (q:R) ∣ r)
    (hι : Function.Injective ι) (hr : ∀ t, (q:R) ∣ S t - 1)
    (hu : u ≠ 0) (hn : ¬(q:ℤ) ∣ n) (hw : w ≠ 0) (hc : (c:ZMod q)=1)
    (hs : a+b=c*u^q) (hb : φ B=(n:k)/((w:k)*(u:k)^q))
    (pair : Pair q g π ι φ x S infinityTarget (some (A,B)) none
       t t₀ r (multiplicity (q:ℤ) (a+b) / q) l) :
    l=(ZMod.castHom (dvd_refl q) E) ((w:ZMod q)*lead q (a+b)/n) := by
  have nd : ¬(q:ℤ) ∣ c := by rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,hc];exact one_ne_zero
  have h : (n:R)*t^q=(w:R)*(u:R)^q*S t := by
    obtain ⟨nt,_,ey⟩ := pair.point
    have nt' := (map_ne_zero_iff _ hι).mpr nt
    rw [pointY,hb,div_eq_div_iff
      (mul_ne_zero (Int.cast_ne_zero.mpr hw) (pow_ne_zero _ (Int.cast_ne_zero.mpr hu)))
      (pow_ne_zero _ nt')] at ey
    apply hι
    rw [map_mul,map_pow,map_intCast,map_mul,map_mul,map_pow,map_intCast,map_intCast,ey,mul_comm]
  have te := pair.difference
  rw [show t₀=0 from pair.point₀,sub_zero,depth_of_sum hu nd hs] at te
  let d := (q:R)^multiplicity (q:ℤ) u
  have dn : d≠0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.out.ne_zero)
  have up : (u:R)=d*(part q u:R) := by
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] using
      congrArg (Int.cast (R:=R)) (decomposition q u).symm
  have f : (n:R)*r^q=(w:R)*(part q u:R)^q*S t := by
    apply mul_left_cancel₀ (pow_ne_zero q dn)
    conv_lhs at h => rw [te,mul_pow]
    rw [up,mul_pow] at h
    linear_combination h
  have e : (n:E)*(π r)^q=(w:E)*(part q u:E)^q := by
    simpa only [map_mul,map_pow,map_intCast,VariableOrbitRayCommon.one ker hr,mul_one]
      using congrArg π f
  have val : π r=l := by simpa [infinityTarget] using pair.moments 0 hgpos
  rw [←val,VariableOrbitRayCommon.sum hu hc hs]
  exact unique hn e

#print axioms unique
#print axioms infinity
end
end Proofs.Beal.VariableOrbitRayParamInfinity
