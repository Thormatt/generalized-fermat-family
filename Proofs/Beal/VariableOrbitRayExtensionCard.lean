module

public import Proofs.Beal.VariableOrbitRayCard
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # The image of a primitive root gives the full finite residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayExtensionCard
open NumberField IsDedekindDomain VariableAmbient VariableWitt VariableIntegral
open VariableOrbitRayResidue
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p q n : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [CharP K q]
    {E : Type*} [Field E] [NumberField E] {z : 𝓞 E}

omit hq [Finite K] [CharP K q] in
theorem exponent {w : K} (hw : IsPrimitiveRoot w p)
    {a b : ℕ} (eq : w^a = w^b) : (a:ZMod p) = b := by
  rw [pow_eq_pow_mod a hw.pow_eq_one,pow_eq_pow_mod b hw.pow_eq_one] at eq
  exact (ZMod.natCast_eq_natCast_iff a b p).mpr
    (hw.pow_inj (Nat.mod_lt _ hp.out.pos) (Nat.mod_lt _ hp.out.pos) eq)

variable (g : E →+* T q K) (size : Nat.card K = q^n)
    (ord : orderOf (q:ZMod p) = n) (hz : IsPrimitiveRoot (red g z) p)

include size ord hz

attribute [local instance] Ideal.Quotient.field in
/-- The residue embeds in K. Its cardinality is a power of q, and the
primitive pth root forces the residue degree to be divisible by n. -/
theorem card : Nat.card (𝓞 E ⧸ (prime g).asIdeal) = q^n := by
  let Q := 𝓞 E ⧸ (prime g).asIdeal
  let j : Q →+* K := (red g).kerLift
  let _ : CharP Q q := (CharP.charP_iff_prime_eq_zero hq.out).mpr
    (j.injective (by rw [map_natCast,map_zero,CharP.cast_eq_zero K q]))
  let _ := Fintype.ofFinite Q
  obtain ⟨m,_,hm⟩ := FiniteField.card Q q
  have c : Nat.card Q = q^(m:ℕ) := Nat.card_eq_fintype_card.trans hm
  have up := Nat.card_le_card_of_injective j j.injective
  rw [c,size,Nat.pow_le_pow_iff_right hq.out.one_lt] at up
  let u : Q := Ideal.Quotient.mk _ z
  have e : red g z ^ (q^(m:ℕ)) = red g z := by
    change j u ^ (q^(m:ℕ)) = j u
    rw [← map_pow, ← hm, FiniteField.pow_card]
  have pow : (q:ZMod p)^(m:ℕ) = 1 := by
    have a := exponent hz (e.trans (pow_one (red g z)).symm)
    simpa only [Nat.cast_pow,Nat.cast_one] using a
  have low := Nat.le_of_dvd m.pos (orderOf_dvd_of_pow_eq_one pow)
  rw [ord] at low
  exact c.trans (congrArg (fun k : ℕ => q^k) (le_antisymm up low))

theorem norm : Ideal.absNorm (prime g).asIdeal = q^n := by
  rw [Ideal.absNorm_apply]
  exact card g size ord hz

theorem onto : Function.Surjective (red g) := by
  have le : Nat.card K ≤ Nat.card (𝓞 E ⧸ RingHom.ker (red g)) := by
    rw [size]
    exact (card g size ord hz).ge
  have sur := ((red g).kerLift_injective.bijective_of_nat_card_le le).surjective
  intro a
  obtain ⟨y,hy⟩ := sur a
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨x,hy⟩

#print axioms card
#print axioms norm
#print axioms onto

end
end Proofs.Beal.VariableOrbitRayExtensionCard
