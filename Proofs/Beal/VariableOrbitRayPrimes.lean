module

public import Proofs.Beal.VariableOrbitRayCard
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic

/-! # All primes over q from the distinct split Witt residues -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayPrimes
open NumberField IsDedekindDomain VariableAmbient VariableWitt VariableIntegral
open VariableOrbitRayResidue
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {E : Type*} [Field E] [NumberField E] {z x : 𝓞 E} {w : ZMod q}
    (G : (ZMod p)ˣ → E →+* T q (ZMod q))

theorem injective (hw : IsPrimitiveRoot w p)
    (hz : ∀ d, red (G d) z = w^(d:ZMod p).val) :
    Function.Injective (fun d => prime (G d)) := by
  intro a b he
  change prime (G a) = prime (G b) at he
  let k := (red (G a) z).val
  have h : z-(k:𝓞 E) ∈ (prime (G a)).asIdeal := by
    rw [mem,map_sub,map_natCast,sub_eq_zero]
    exact (ZMod.natCast_zmod_val _).symm
  rw [he,mem,map_sub,map_natCast,sub_eq_zero,
    show (k:ZMod q) = red (G a) z from ZMod.natCast_zmod_val _,hz,hz] at h
  exact Units.ext (ZMod.val_injective _ (hw.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h.symm))

/-- The indicated product exhausts the absolute norm of the exponent ideal. -/
theorem factor (dim : Module.finrank ℤ (𝓞 E) = (p-1)*(q-1))
    (hx : IsPrimitiveRoot x q) (root : ∀ d, G d (x:E) = ξ q (ZMod q))
    (inj : Function.Injective (fun d => prime (G d))) :
    Ideal.span {(q:𝓞 E)} = (∏ d, (prime (G d)).asIdeal)^(q-1) := by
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
  have count : A.absNorm = q^(p-1) := by
    rw [show A = ∏ d, (prime (G d)).asIdeal from rfl, map_prod]
    simp only [VariableOrbitRayCard.norm, Finset.prod_const, Finset.card_univ,
      ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  obtain ⟨B,hB⟩ := d
  have eq := congrArg Ideal.absNorm hB
  rw [Ideal.absNorm_span_natCast,dim,map_mul,map_pow,count,←pow_mul] at eq
  have one : B.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hq.out.pos _)
    (eq.symm.trans (mul_one _).symm)
  rw [Ideal.absNorm_eq_one_iff,← Ideal.one_eq_top] at one
  rw [hB,one,mul_one]

theorem cover (hw : IsPrimitiveRoot w p)
    (dim : Module.finrank ℤ (𝓞 E) = (p-1)*(q-1))
    (hx : IsPrimitiveRoot x q) (root : ∀ d, G d (x:E) = ξ q (ZMod q))
    (hz : ∀ d, red (G d) z = w^(d:ZMod p).val) :
    Function.Injective (fun d => prime (G d)) ∧
    ∀ P : HeightOneSpectrum (𝓞 E), (q:𝓞 E) ∈ P.asIdeal →
      P ∈ Set.range (fun d => prime (G d)) := by
  have inj := injective G hw hz
  refine ⟨inj,fun P hP => ?_⟩
  have d := Ideal.dvd_span_singleton.mpr hP
  rw [factor G dim hx root inj] at d
  obtain ⟨a,_,ha⟩ := (P.prime.dvd_finsetProd_iff _).mp (P.prime.dvd_of_dvd_pow d)
  exact ⟨a, HeightOneSpectrum.ext
    ((prime (G a)).isMaximal.eq_of_le P.2.ne_top (Ideal.le_of_dvd ha))⟩

#print axioms injective
#print axioms factor
#print axioms cover

end
end Proofs.Beal.VariableOrbitRayPrimes
