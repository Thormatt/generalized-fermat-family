module

public import Proofs.Beal.VariableOrbitZeta
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

/-! # Ideal counts for prime powers in a Galois number field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMIdealCount
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Ideal NumberField UniqueFactorizationMonoid Finset DirichletCharacter
open SeventeenIdealCount
open scoped Classical
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

/- The ideal count argument of VariableOrbitZeta applies to every
   Galois field. Only the cyclotomic formula for the degree is dropped. -/
variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
abbrev primesAbove (p : ℕ) := (span {(p:ℤ)}).primesOver (𝓞 K)
local instance overFintype (p : ℕ) : Fintype (primesAbove K p) :=
  (Algebra.QuasiFinite.finite_primesOver _).fintype

abbrev degree (p : ℕ) := (span {(p:ℤ)}).inertiaDegIn (𝓞 K)
abbrev ramification (p : ℕ) := (span {(p:ℤ)}).ramificationIdxIn (𝓞 K)

theorem prime_count (p : ℕ) [Fact p.Prime] :
    (primesAbove K p).ncard * (ramification K p * degree K p) = Module.finrank ℚ K := by
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (span {(p:ℤ)}) (𝓞 K) Gal(K/ℚ)
  rw [IsGalois.card_aut_eq_finrank] at h
  exact h

theorem prime_norm (p : ℕ) [Fact p.Prime] (P : primesAbove K p) :
    Ideal.absNorm P.1 = p ^ degree K p := by
  have := P.2.1
  have := P.2.2
  rw [←Ideal.pow_inertiaDeg p P.1,
    ←Ideal.inertiaDegIn_eq_inertiaDeg (span {(p:ℤ)}) P.1 Gal(K/ℚ)]

variable {K} {p : ℕ} [hp : Fact p.Prime]

theorem degree_pos : 0 < degree K p :=
  Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K/ℚ))

private def idealProduct (L : Multiset (primesAbove K p)) : Ideal (𝓞 K) :=
  (L.map Subtype.val).prod

private theorem norm_product (L : Multiset (primesAbove K p)) :
    (idealProduct L).absNorm = p ^ (degree K p * L.card) := by
  induction L using Multiset.induction_on with
  | empty => simp [idealProduct]
  | cons a L ih =>
    rw [show idealProduct (a ::ₘ L) = a.1 * idealProduct L by simp [idealProduct],
      map_mul, ih, prime_norm K p a, Multiset.card_cons, Nat.mul_add, Nat.mul_one, pow_add, mul_comm]

omit [IsGalois ℚ K] in
private theorem recover_factors (L : Multiset (primesAbove K p)) :
    normalizedFactors (idealProduct L) = L.map Subtype.val := by
  apply normalizedFactors_prod_of_prime
  intro P hP
  obtain ⟨Q, _, rfl⟩ := Multiset.mem_map.mp hP
  have pn : (span {(p:ℤ)}) ≠ ⊥ := by simpa using (show (p:ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  exact (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_mem_primesOver pn Q.2)).mpr Q.2.1

omit [IsGalois ℚ K] in
private theorem product_injective : Function.Injective (idealProduct (K:=K) (p:=p)) := by
  intro L M h
  apply Multiset.map_injective (f := Subtype.val) Subtype.val_injective
  rw [←recover_factors L, ←recover_factors M, h]

private theorem decompose {k : ℕ} (I : normFiber K (p^k)) :
    ∃ L : Multiset (primesAbove K p), idealProduct L = I.1 ∧ degree K p * L.card = k := by
  have nonzero : I.1 ≠ ⊥ := by
    intro h
    have eq := I.2
    rw [h, absNorm_bot] at eq
    exact (pow_ne_zero k hp.out.ne_zero) eq.symm
  let factors := normalizedFactors I.1
  have lies (P : {P // P ∈ factors}) : P.1 ∈ primesAbove K p := by
    obtain ⟨prime, le⟩ := (Ideal.mem_normalizedFactors_iff nonzero).mp P.2
    refine ⟨prime, (Ideal.liesOver_span_iff prime.ne_top (Nat.prime_iff_prime_int.mp hp.out)).mpr ?_⟩
    have powmem := I.1.absNorm_mem
    rw [I.2, Nat.cast_pow] at powmem
    simpa using prime.mem_of_pow_mem k (le powmem)
  let L := factors.attach.map (fun P => (⟨P.1,lies P⟩ : primesAbove K p))
  have projected : L.map Subtype.val = factors := by
    rw [show L.map Subtype.val = factors.attach.map Subtype.val by simp [L, Multiset.map_map]]
    exact Multiset.attach_map_val _
  have product : idealProduct L = I.1 := by
    rw [idealProduct, projected]
    exact Ideal.prod_normalizedFactors_eq_self nonzero
  exact ⟨L, product, Nat.pow_right_injective hp.out.one_lt
    ((norm_product L).symm.trans ((congrArg Ideal.absNorm product).trans I.2))⟩

private theorem fiber_card (t : ℕ) :
    Nat.card (normFiber K (p^(degree K p*t))) = Nat.card (Sym (primesAbove K p) t) := by
  let f (L : Sym (primesAbove K p) t) : normFiber K (p^(degree K p*t)) :=
    ⟨idealProduct L.1, (norm_product L.1).trans (by rw [L.2])⟩
  apply (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · intro a b eq
    exact Sym.ext (product_injective (congrArg Subtype.val eq))
  · intro I
    obtain ⟨L, eq, size⟩ := decompose I
    exact ⟨⟨L,Nat.mul_left_cancel degree_pos size⟩,Subtype.ext eq⟩

/-- The binomial coefficient determined by the number and residue degree
of the primes above p. -/
def localCoefficient (K : Type) [Field K] [NumberField K] (p k : ℕ) : ℕ :=
  if degree K p ∣ k then
    ((primesAbove K p).ncard + k / degree K p - 1).choose (k / degree K p)
  else 0

/-- Coefficient of a prime power in the actual ideal-counting series.
When the residue degree divides k, the ideals correspond to multisets
of k/f primes above p. -/
theorem prime_power_count (p k : ℕ) [Fact p.Prime] :
    Nat.card (normFiber K (p^k)) = localCoefficient K p k := by
  unfold localCoefficient
  split_ifs with h
  · rw [←Nat.mul_div_cancel' h, fiber_card (K:=K) (k / degree K p)]
    rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Set.fintypeCard_eq_ncard]
    simp [Nat.mul_div_cancel_left _ (degree_pos (K:=K) (p:=p))]
  · have : IsEmpty (normFiber K (p^k)) := ⟨fun I => by
      obtain ⟨L, _, size⟩ := decompose I
      exact h ⟨L.card,size.symm⟩⟩
    exact Nat.card_of_isEmpty


#print axioms prime_count
#print axioms prime_power_count

end
end Proofs.Beal.VariableOrbitCMIdealCount
