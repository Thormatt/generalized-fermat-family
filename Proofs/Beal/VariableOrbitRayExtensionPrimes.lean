module

public import Proofs.Beal.VariableOrbitRayExtensionFrob
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic

/-! # All primes over q by a transversal to the residue Frobenius action -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayExtensionPrimes
open NumberField IsDedekindDomain VariableAmbient VariableWitt VariableIntegral
open VariableOrbitRayResidue
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p q n : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

omit hq in
/-- A transversal to the action of q on nonzero exponents. -/
theorem representatives (pos : 0<n) (ord : orderOf (q:ZMod p) = n) :
    ∃ r : Fin ((p-1)/n) → (ZMod p)ˣ,
      n * Fintype.card (Fin ((p-1)/n)) = p-1 ∧
      (∀ a b k, (r a:ZMod p) * (q:ZMod p)^k = r b → a = b) ∧
      ∀ d : (ZMod p)ˣ, ∃ a k, k<n ∧ (r a:ZMod p) * (q:ZMod p)^k = d := by
  classical
  have fin : IsOfFinOrder (q:ZMod p) := orderOf_pos_iff.mp (ord.symm ▸ pos)
  let u := fin.isUnit.unit
  have entry : (u:ZMod p) = q := rfl
  have order : orderOf u = n := (orderOf_units (y:=u)).symm.trans ord
  let H := Subgroup.zpowers u
  let D := (ZMod p)ˣ ⧸ H
  let π : (ZMod p)ˣ →* D := QuotientGroup.mk' H
  have count : p-1 = Nat.card D * n := by
    have e := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    rw [Nat.card_units,Nat.card_zmod,show Nat.card H = n from (Nat.card_zpowers u).trans order] at e
    exact e
  let _ := Fintype.ofFinite D
  have idx : Fintype.card D = (p-1)/n := by
    rw [count,Nat.mul_div_cancel _ pos,Nat.card_eq_fintype_card]
  let e := (Fintype.equivFinOfCardEq idx).symm
  choose r hr using fun a => QuotientGroup.mk_surjective (s:=H) (e a)
  have key (a) : π (r a) = e a := hr a
  refine ⟨r,?_,?_,?_⟩
  · rw [Fintype.card_fin,← idx,←Nat.card_eq_fintype_card,Nat.mul_comm,count]
  · intro a b k eq
    have eab : r a * u^k = r b := Units.ext (by rw [Units.val_mul,Units.val_pow_eq_pow_val,entry,eq])
    have hu : π u = 1 := (QuotientGroup.eq_one_iff u).mpr (Subgroup.mem_zpowers u)
    have h := congrArg π eab
    rw [map_mul,map_pow,hu,one_pow,mul_one,key,key] at h
    exact e.injective h
  · intro d
    let a := e.symm (π d)
    have equal : π (r a) = π d := (key a).trans (e.apply_symm_apply _)
    have h : (r a)⁻¹ * d ∈ H := QuotientGroup.eq.mp equal
    obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp ((isOfFinOrder_of_finite u).mem_zpowers_iff_mem_range_orderOf.mp h)
    refine ⟨a,k,(Finset.mem_range.mp hk).trans_eq order,?_⟩
    have f : r a * u^k = d := by rw [eq,mul_inv_cancel_left]
    exact (show (r a:ZMod p) * (q:ZMod p)^k = (↑(r a * u^k):ZMod p) by
      rw [Units.val_mul,Units.val_pow_eq_pow_val,entry]).trans (congrArg Units.val f)

variable {K : Type*} [Field K] [Finite K] [CharP K q] {w : K}
    {E : Type*} [Field E] [NumberField E] {z x : 𝓞 E}
    {I : Type*} (G : I → E →+* T q K) (r : I → (ZMod p)ˣ)
    (hw : IsPrimitiveRoot w p) (size : Nat.card K = q^n)
    (ord : orderOf (q:ZMod p) = n)
    (hz : ∀ d, red (G d) z = w^(r d:ZMod p).val)

omit [NumberField E] in
include hw hz in
theorem primitive (d : I) : IsPrimitiveRoot (red (G d) z) p := by
  rw [hz]
  exact hw.pow_of_coprime _ (ZMod.val_coe_unit_coprime _)

include hw size ord hz in
theorem orbit {a b : I} (same : prime (G a) = prime (G b)) :
    ∃ k : ℕ, k<n ∧ (r a:ZMod p)*(q:ZMod p)^k = r b := by
  obtain ⟨k,lt,h⟩ := VariableOrbitRayExtensionFrob.conjugate (G a) size ord
    (primitive G r hw hz a) (G b) same
  specialize h z
  rw [hz,hz,←pow_mul] at h
  have e := VariableOrbitRayExtensionCard.exponent hw h.symm
  exact ⟨k,lt,by simpa only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val] using e⟩

variable [Fintype I]

include hw size ord hz in
theorem cover (count : n*Fintype.card I = p-1)
    (sep : ∀ a b k, (r a:ZMod p)*(q:ZMod p)^k = r b → a=b)
    (dim : Module.finrank ℤ (𝓞 E) = (p-1)*(q-1))
    (hx : IsPrimitiveRoot x q) (root : ∀ d, G d (x:E) = ξ q K) :
    Function.Injective (fun d => prime (G d)) ∧
    ∀ P : HeightOneSpectrum (𝓞 E), (q:𝓞 E) ∈ P.asIdeal →
      P ∈ Set.range (fun d => prime (G d)) := by
  have inj : Function.Injective (fun d => prime (G d)) := by
    intro a b he
    obtain ⟨k,_,ek⟩ := orbit G r hw size ord hz (a:=a) (b:=b) he
    exact sep a b k ek
  let A := ∏ d, (prime (G d)).asIdeal
  have dvd : A ∣ Ideal.span {x-1} := by
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ ne
      apply Ideal.isCoprime_of_isMaximal
      exact fun eq => ne (inj (HeightOneSpectrum.ext eq))
    · intro d _
      rw [Ideal.dvd_span_singleton,mem,map_sub,map_one,red_xi _ x (root d),sub_self]
  have d : A^(q-1) ∣ Ideal.span {(q:𝓞 E)} := by
    apply (pow_dvd_pow_of_dvd dvd (q-1)).trans
    rw [Ideal.span_singleton_pow,Ideal.dvd_span_singleton,Ideal.mem_span_singleton]
    obtain ⟨y,_,hy⟩ := hx.self_sub_one_pow_dvd_order (Nat.sub_lt hq.out.pos Nat.one_pos)
    exact ⟨y,hy.trans (mul_comm ..)⟩
  have norm (d : I) : Ideal.absNorm (prime (G d)).asIdeal = q^n :=
    VariableOrbitRayExtensionCard.norm (G d) size ord (primitive G r hw hz d)
  have total : A.absNorm = q^(p-1) := by
    rw [show A = ∏ d, (prime (G d)).asIdeal from rfl, map_prod]
    simp only [norm,Finset.prod_const,Finset.card_univ,←pow_mul,count]
  obtain ⟨B,hB⟩ := d
  have eq := congrArg Ideal.absNorm hB
  rw [Ideal.absNorm_span_natCast,dim,map_mul,map_pow,total,←pow_mul] at eq
  have one : B.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hq.out.pos _)
    (eq.symm.trans (mul_one _).symm)
  rw [Ideal.absNorm_eq_one_iff,← Ideal.one_eq_top] at one
  refine ⟨inj,fun P hP => ?_⟩
  have hd := Ideal.dvd_span_singleton.mpr hP
  rw [hB,one,mul_one] at hd
  obtain ⟨a,_,ha⟩ := (P.prime.dvd_finsetProd_iff _).mp (P.prime.dvd_of_dvd_pow hd)
  exact ⟨a, HeightOneSpectrum.ext
    ((prime (G a)).isMaximal.eq_of_le P.2.ne_top (Ideal.le_of_dvd ha))⟩

#print axioms representatives
#print axioms primitive
#print axioms orbit
#print axioms cover

end
end Proofs.Beal.VariableOrbitRayExtensionPrimes
