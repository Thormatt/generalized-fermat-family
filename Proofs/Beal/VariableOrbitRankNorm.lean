module

public import Proofs.Beal.VariableOrbitRankSubfield
import all Proofs.Beal.VariableTwoSubfields
import Proofs.Beal.ExceptionalUnramifiedCharacter
import Mathlib.Tactic

/-! # Relative norm on fixed classes

The norm of an integral representative extends to the square of a fixed
class. Raising its class downstairs to a suitable power removes both the
square on extension and any two-torsion in the extension kernel.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankNorm
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

open NumberField VariableClassAction
open VariableAwayFields (Range)
open VariableOrbitRankSubfield (F degree)
open VariableOrbitRankInvolutions (τ)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)
local notation "extend" => ClassGroup.extendedHom (𝓞 (F E h)) (𝓞 E)

include ho in
theorem norm (x : ClassGroup (𝓞 E)) (fix : action E (τ E h) x = x) :
    ∃ y : ClassGroup (𝓞 (F E h)), extend y = x^2 := by
  let σ := (τ E h).toRatAlgEquiv
  let H := Subgroup.zpowers σ
  let _ : IsGalois (F E h) E := IsGalois.of_fixed_field E H
  rw [← degree E h]
  apply FortyOneNorm.fixed_power
  intro δ
  rw [← ExceptionalUnramifiedCharacter.action_eq]
  let g := (IntermediateField.subgroupEquivAlgEquiv H).symm δ
  have eq : (g:Gal(E/ℚ)).toRingEquiv = δ.toRingEquiv :=
    RingEquiv.ext fun y => congrFun
      (IntermediateField.coe_subgroupEquivAlgEquiv_symm_apply H δ) y
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr g.property
  rw [←eq,←hn]
  exact VariableTwoSubfields.fixed_power ℚ E σ x fix n

include ho in
theorem lifts (x : ClassGroup (𝓞 E)) (hx : x^q = 1) (fix : action E (τ E h) x = x) :
    ∃ y : ClassGroup (𝓞 (F E h)), y^q = 1 ∧ extend y = x := by
  obtain ⟨y,hy⟩ := norm E h x fix
  have dbl : 2 * ((q+1)/2) = q+1 := by obtain ⟨k,hk⟩ := ho.out; omega
  let w := y^((q+1)/2)
  have hw : extend w = x := by
    unfold w
    rw [map_pow,hy,← pow_mul,dbl,pow_succ,hx,one_mul]
  have ker := VariableTransfer.principal_power (E:=E) (w^q) (by rw [map_pow,hw,hx])
  rw [degree E h] at ker
  refine ⟨w^(q+1),?_,by rw [map_pow,hw,pow_succ,hx,one_mul]⟩
  rw [← pow_mul,mul_comm,pow_mul]
  exact orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one ker).trans ⟨_,dbl.symm⟩)

#print axioms norm
#print axioms lifts

end
end Proofs.Beal.VariableOrbitRankNorm
