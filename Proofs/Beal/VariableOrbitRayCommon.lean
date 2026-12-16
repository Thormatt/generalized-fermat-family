module

public import Proofs.Beal.VariableCommonDepth
import Mathlib.Tactic

/-! # One leading residue for every localization of a global pair

The leading residue of an integer uses exact signed division by its
full q-part. For a sum of the form c·u^q with c=1 modulo q the
leading residue equals that of u.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayCommon
open VariableCusp (Branch Pair)
noncomputable section
set_option maxHeartbeats 1000000

def part (q : ℕ) (n : ℤ) : ℤ := n / (q:ℤ)^multiplicity (q:ℤ) n

def lead (q : ℕ) (n : ℤ) : ZMod q := part q n

def scalar (p q : ℕ) [Fact q.Prime] (br : Branch) (a b : ℤ) : ZMod q :=
  match br with
  | .axis => ((a:ZMod q)-b)*lead q (a*b) / ((a:ZMod q)+b)^3
  | .unramified => 2*lead q (a+b) / ((p:ZMod q)^(VariableRealUnit.scale p q)*((a:ZMod q)-b))
  | .ramified => lead q (a+b) / ((a:ZMod q)-b)

variable {q : ℕ} [hq : Fact q.Prime] {a b u c : ℤ}

omit hq in
theorem decomposition (q : ℕ) (n : ℤ) : (q:ℤ)^multiplicity (q:ℤ) n * part q n = n :=
  Int.mul_ediv_cancel' (pow_multiplicity_dvd _ _)

theorem nonzero (hu : u≠0) : lead q u≠0 := by
  have ne := hq.out.ne_one
  have fin : FiniteMultiplicity (q:ℤ) u := Int.finiteMultiplicity_iff.mpr ⟨by simpa,hu⟩
  obtain ⟨v,hv,hn⟩ := fin.exists_eq_pow_mul_and_not_dvd
  have e : part q u=v := by
    unfold part
    conv_lhs => lhs; rw [hv]
    exact Int.mul_ediv_cancel_left _ (pow_ne_zero _ (Int.natCast_ne_zero.mpr hq.out.ne_zero))
  rw [lead,e,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hn

theorem sum (hu : u≠0) (hc : (c:ZMod q)=1) (hs : a+b=c*u^q) :
    lead q (a+b)=lead q u := by
  have nd : ¬(q:ℤ) ∣ c := by rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,hc]; exact one_ne_zero
  have nc : c ≠ 0 := fun e => nd (e ▸ dvd_zero _)
  have ne := hq.out.ne_one
  have fin : FiniteMultiplicity (q:ℤ) (c*u^q) := Int.finiteMultiplicity_iff.mpr
    ⟨by simpa,mul_ne_zero nc (pow_ne_zero _ hu)⟩
  have prime := Nat.prime_iff_prime_int.mp hq.out
  have e : multiplicity (q:ℤ) (a+b)=multiplicity (q:ℤ) u*q := by
    rw [hs,multiplicity_mul prime fin,multiplicity_eq_zero_of_not_dvd nd,zero_add,
      multiplicity_pow prime,Nat.mul_comm]
  have h : part q (a+b)=c*part q u^q := by
    apply mul_left_cancel₀ (pow_ne_zero (multiplicity (q:ℤ) (a+b))
      (Int.natCast_ne_zero.mpr hq.out.ne_zero))
    rw [decomposition,e,pow_mul,mul_left_comm,←mul_pow,decomposition,hs]
  rw [lead,h,Int.cast_mul,Int.cast_pow,hc,one_mul,ZMod.pow_card,lead]

variable {R E k L : Type*} [CommRing R] [Field E] [Field k] [Field L]
    [CharP E q] {π : R →+* E} {ι : R →+* k} {φ : L →+* k}
    {g m : ℕ} {x t t₀ r : R} {S : R → R} {target : ℕ → E}
    {P P₀ : Option (L × L)} {l : E}

omit hq [CharP E q] in
theorem one (ker : ∀ r, π r=0 ↔ (q:R) ∣ r) (hr : ∀ t, (q:R) ∣ S t - 1)
    (u : R) : π (S u)=1 := by
  have h := (ker _).mpr (hr u)
  rwa [map_sub,map_one,sub_eq_zero] at h

omit hq in
theorem common (d : Pair q g π ι φ x S target P P₀ t t₀ r m l) : π t=π t₀ := by
  have h := congrArg π d.difference
  rwa [map_sub,map_mul,map_pow,map_natCast,CharP.cast_eq_zero E q,
    zero_pow (show m≠0 by have := d.positive;omega),zero_mul,sub_eq_zero] at h

#print axioms decomposition
#print axioms nonzero
#print axioms sum
#print axioms common
end
end Proofs.Beal.VariableOrbitRayCommon
