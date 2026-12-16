module

public import Proofs.Beal.VariableOrbitRayParamAxis
public import Proofs.Beal.VariableOrbitRayParamInfinity
public import Proofs.Beal.VariableOrbitRayBranch
import all Proofs.Beal.VariableAwayNumerators
import all Proofs.Beal.VariableNumerators
import Mathlib.Tactic

/-! # Simultaneous leading scalar for all embeddings

The explicit scalar uses the two integer bases and the branch only.
Multiplying it by the branch scale removes the difference between
the two infinity cases.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayParameter
open NumberField VariableRealFactor VariableSubstitution VariableCusp
open VariableOrbitRayCommon (scalar lead)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

variable {p q g : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {a b : ℤ} {K : Type*} [Field K] [NumberField K] {z : K} {hz : IsPrimitiveRoot z p}
    {br : Branch} {P P₀ : Option (F K × F K)}

theorem conductor (hpq : q≠p) : (p:ZMod q) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_prime hp.out]
  exact not_or.mpr ⟨hq.out.ne_one,hpq⟩

theorem scaled (hpq : q≠p) (odd : Odd q) (br : Branch) (a b : ℤ) :
    scalar p q br a b * VariableOrbitRayBranch.scale p q br =
      if br=.axis then 2*((a:ZMod q)-b)*lead q (a*b)/((a:ZMod q)+b)^3
      else lead q (a+b)/((a:ZMod q)-b) := by
  cases br with
  | axis =>
    simp only [scalar,VariableOrbitRayBranch.scale,ite_true]
    ring
  | ramified => simp [scalar,VariableOrbitRayBranch.scale]
  | unramified =>
    have t := VariableOrbitRayAxis.two odd
    have d := conductor hpq
    simp only [scalar,VariableOrbitRayBranch.scale,reduceCtorEq,ite_false]
    by_cases n : (a:ZMod q)-b=0
    · simp [n]
    · field_simp

theorem nonzero (h : Global hz q a b br P P₀) (hg : 2*g+1=q) (hpq : q≠p) :
    scalar p q br a b≠0 := by
  have nz := conductor hpq
  cases h with
  | axis u y ε hn h he hre =>
    have hu : (u:ZMod q) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr h.2.2.1
    have hε : (ε:ZMod q) ≠ 0 := by
      have e : (ε:ZMod q)^2=1 := by rw [←Int.cast_pow,he,Int.cast_one]
      exact fun h => by simp [h] at e
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hre
    rw [Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_pow,sub_eq_zero] at e
    rw [scalar,e,←Int.cast_add,h.2.2.2.1,Int.cast_pow]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hε (pow_ne_zero _ hu))
      (VariableOrbitRayCommon.nonzero hn)) (pow_ne_zero _ (pow_ne_zero _ hu))
  | unramified u y hu h =>
    obtain ⟨_,hs,_,nu,eq,_,_⟩ := h
    have d := difference_unit hg hs nu
    have n : a+b ≠ 0 := eq.symm ▸ pow_ne_zero _ hu
    rw [scalar,←Int.cast_sub]
    exact div_ne_zero (mul_ne_zero (residue_two_ne hg) (VariableOrbitRayCommon.nonzero n))
      (mul_ne_zero (pow_ne_zero _ nz) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr d))
  | ramified u y hu h =>
    obtain ⟨_,hs,_,nu,eq,_,_⟩ := h
    have d := difference_unit hg hs nu
    have n : a+b ≠ 0 := by
      rw [eq]
      exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero)) (pow_ne_zero _ hu)
    rw [scalar,←Int.cast_sub]
    exact div_ne_zero (VariableOrbitRayCommon.nonzero n)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr d)

variable [IsCMField K] {R E k : Type*} [CommRing R] [Field E] [Field k]
    {π : R →+* E} {ι : R →+* k} {x d t t₀ r : R} {S : R → R} [CharP E q]
    [CharZero k] [IsAdicComplete (Ideal.span {(q:R)}) R] [IsDomain R] [CharZero R]

theorem unique (h : Global hz q a b br P P₀)
    (hg : 2*g+1=q) (hgpos : 0<g) (hpq : q ≠ p)
    (surj : Function.Surjective π) (ker : ∀ r, π r=0 ↔ (q:R) ∣ r)
    (ρ : O K →+* R) (hι : Function.Injective ι) (φ : F K →+* k)
    (compat : ∀ y : O K, φ (y:F K)=ι (ρ y))
    (hr : ∀ t, (q:R) ∣ S t-1) {l : E}
    (pair : Pair q g π ι φ x S (br.target g (π (ρ (delta hz))) (π x)) P P₀
      t t₀ r (br.depth q a b) l) :
    l=(ZMod.castHom (dvd_refl q) E) (scalar p q br a b) := by
  cases h with
  | axis u y ε hn h he hre =>
    exact VariableOrbitRayParamAxis.axis hg hgpos hpq surj ker ρ hι φ compat hr hn h he hre pair
  | unramified u y hu h =>
    obtain ⟨_,hs,_,nu,eq,_,_⟩ := h
    have hn : ¬(q:ℤ) ∣ (p:ℤ)^(VariableRealUnit.scale p q)*(a-b) := by
      intro e
      exact difference_unit hg hs nu (((Nat.prime_iff_prime_int.mp hq.out).dvd_or_dvd e).resolve_left
        (fun h => away_conductor_ne hpq ((Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow h)))
    have f := VariableOrbitRayParamInfinity.infinity hgpos ker hι hr hu hn
      (show (2:ℤ)≠0 by decide) (show ((1:ℤ):ZMod q)=1 by simp)
      (a:=a) (b:=b) (by rw [one_mul,eq]) (by
        simp only [map_div₀,map_pow,map_mul,map_sub,map_natCast,map_intCast,map_ofNat,
          Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_sub,Int.cast_ofNat]) pair
    simpa only [scalar,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_sub,
      Int.cast_ofNat] using f
  | ramified u y hu h =>
    obtain ⟨_,hs,_,nu,eq,_,_⟩ := h
    have hn : ¬(q:ℤ) ∣ 2^(q-1)*(a-b) := by
      intro e
      exact difference_unit hg hs nu (((Nat.prime_iff_prime_int.mp hq.out).dvd_or_dvd e).resolve_left
        (fun h => two_nondvd hg ((Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow h)))
    have hc : (↑((p:ℤ)^(q-1)):ZMod q)=1 := by
      rw [Int.cast_pow,Int.cast_natCast,ZMod.pow_card_sub_one_eq_one (conductor hpq)]
    have f := VariableOrbitRayParamInfinity.infinity hgpos ker hι hr hu hn
      (show (1:ℤ)≠0 by decide) hc eq (by
        simp only [map_div₀,map_pow,map_mul,map_sub,map_intCast,map_ofNat,Int.cast_mul,
          Int.cast_pow,Int.cast_ofNat,Int.cast_sub,Int.cast_one,one_mul]) pair
    simpa only [scalar,Int.cast_one,Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_ofNat,
      ZMod.pow_card_sub_one_eq_one (show (2:ZMod q)≠0 from residue_two_ne hg),one_mul] using f

theorem common (h : Global hz q a b br P P₀)
    (hg : 2*g+1=q) (hgpos : 0<g) (hpq : q ≠ p)
    (surj : Function.Surjective π) (ker : ∀ r, π r=0 ↔ (q:R) ∣ r)
    (ρ : O K →+* R) (hι : Function.Injective ι) (φ : F K →+* k)
    (compat : ∀ y : O K, φ (y:F K)=ι (ρ y)) (hd : (q:R) ∣ x^q+d)
    (hc : φ (constant (D hz) (br.scale p q (D hz))) = ι d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t-1) :
    ∃ t t₀ r, Pair q g π ι φ x S (br.target g (π (ρ (delta hz))) (π x)) P P₀
      t t₀ r (br.depth q a b) ((ZMod.castHom (dvd_refl q) E) (scalar p q br a b)) := by
  obtain ⟨t,t₀,r,l,pair⟩ :=
    h.common_parameters hg hgpos hpq surj ker ρ hι φ compat hd hc hs hr
  rw [←unique h hg hgpos hpq surj ker ρ hι φ compat hr pair]
  exact ⟨t,t₀,r,pair⟩

#print axioms scaled
#print axioms nonzero
#print axioms unique
#print axioms common
end
end Proofs.Beal.VariableOrbitRayParameter
