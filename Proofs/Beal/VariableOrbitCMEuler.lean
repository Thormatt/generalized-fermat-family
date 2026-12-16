module

public import Proofs.Beal.VariableOrbitCMRestriction
public import Proofs.Beal.VariableOrbitCMCyclotomic
public import Proofs.Beal.VariableOrbitCMFiltered
import Mathlib.Tactic

/-! # Local factors of Galois subfields with squarefree cyclotomic level -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMEuler
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField Ideal IsCyclotomicExtension.Rat
open VariableOrbitCMFourier (characters)
open VariableOrbitCMIdealCount (degree primesAbove)
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8500

variable {N : ℕ} [NeZero N]

theorem size (H : Subgroup (ZMod N)ˣ) : (characters H).card = H.index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=H))
  rw [VariableOrbitCMFourier.card, Subgroup.index_mul_card, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

variable (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsScalarTower ℚ K E] [IsGalois ℚ K]
    [IsCyclotomicExtension {N} ℚ E]

abbrev projection (N : ℕ) [NeZero N] [IsCyclotomicExtension {N} ℚ E] :=
  (AlgEquiv.restrictNormalHom (F:=ℚ) (K₁:=E) K).comp
    (galEquivZMod N E).symm.toMonoidHom

local notation "α" => projection K E N

theorem onto : Function.Surjective α := by
  let _ := IsCyclotomicExtension.isGalois {N} ℚ E
  exact (VariableOrbitCMRestriction.onto K E).comp (galEquivZMod N E).symm.surjective

variable {p m : ℕ} [hp : Fact p.Prime] [NeZero m] (P : Ideal (𝓞 K))
    [P.IsMaximal] [P.LiesOver (span {(p:ℤ)})]

theorem inertia_index (p : ℕ) [Fact p.Prime] [P.LiesOver (span {(p:ℤ)})] :
    (P.inertia Gal(K/ℚ)).index = degree K p * (primesAbove K p).ncard := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card (P.inertia Gal(K/ℚ)) from Nat.card_pos)
  rw [Subgroup.index_mul_card,Ideal.card_inertia_eq_ramificationIdxIn (span {(p:ℤ)}) P,
      IsGalois.card_aut_eq_finrank,←VariableOrbitCMIdealCount.prime_count K p]
  unfold VariableOrbitCMIdealCount.ramification
  ac_rfl

variable (Q : Ideal (𝓞 E)) [Q.IsMaximal] [Q.LiesOver P]
omit [P.IsMaximal] [P.LiesOver (span {(p:ℤ)})] in
include hp in
theorem above (dv : m ∣ N) (split : N=m ∨ N=p*m) (cop : p.Coprime m)
    [Q.LiesOver (span {(p:ℤ)})] :
    (P.inertia Gal(K/ℚ)).comap α = (α).ker ⊔ (ZMod.unitsMap dv).ker := by
  let _ := IsCyclotomicExtension.isGalois {N} ℚ E
  let e := (galEquivZMod N E).symm.toMonoidHom
  have surj : Function.Surjective e := (galEquivZMod N E).symm.surjective
  have eq : ((ZMod.unitsMap dv).ker).map α = P.inertia Gal(K/ℚ) := by
    rw [←VariableOrbitCMCyclotomic.inertia E Q dv split cop,
      projection,←Subgroup.map_map,Subgroup.map_comap_eq_self_of_surjective surj]
    exact VariableOrbitCMRestriction.inertia K E P Q
  rw [←eq,Subgroup.comap_map_eq,sup_comm]

theorem local_factor (p : ℕ) [hp : Fact p.Prime] (dv : m ∣ N)
    (split : N=m ∨ N=p*m) (cop : p.Coprime m) (T : ℂ) :
    (∏ χ ∈ characters (α).ker, (1-χ.primitiveCharacter (p:ZMod χ.conductor)*T)) =
      (1-T^(degree K p))^(primesAbove K p).ncard := by
  obtain ⟨P,hm,hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S:=𝓞 K) (span {(p:ℤ)})
  obtain ⟨Q,hn,he⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 E) P
  let _ : Q.LiesOver (span {(p:ℤ)}) := Ideal.LiesOver.trans Q P _
  obtain ⟨b,red,frob⟩ := VariableOrbitCMCyclotomic.frobenius E Q dv cop
  have eq := above K E P Q dv split cop
  refine VariableOrbitCMFiltered.local_factor _ dv split cop b red
    VariableOrbitCMIdealCount.degree_pos ?_ ?_ T
  · intro k
    rw [←eq,Subgroup.mem_comap,map_pow]
    exact VariableOrbitCMPeriod.period K p P (α b)
      (VariableOrbitCMRestriction.restrict_congruence K E P Q _ p frob) k
  rw [←eq,size,Subgroup.index_comap_of_surjective _ (onto K E),inertia_index K P p]

#print axioms above
#print axioms local_factor

end
end Proofs.Beal.VariableOrbitCMEuler
