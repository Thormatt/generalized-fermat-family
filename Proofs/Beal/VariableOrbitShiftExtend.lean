module

public import Proofs.Beal.VariableOrbitShiftRestrict
public import Proofs.Beal.VariableOrbitShiftTeich
import Mathlib.Tactic

/-! # Kill an invariant reflected character by restriction to conductor q -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftExtend
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableClassAction
open VariableOrbitRaySlopeCharacter (aut)
open VariableOrbitCompositeProjection (pair spec)
open VariableAwayFields (embed xi_primitive z_primitive)
open IsCyclotomicExtension.Rat
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ
local notation "W" => (ZMod (p*q))ˣ
local notation "Cl" => ClassGroup (𝓞 E)
local notation "π₀" => pair h.ne.symm
set_option maxHeartbeats 2800000
set_option maxRecDepth 9000

open VariableOrbitShiftRestrict (commute fixes left)
variable {G : Type*} [CommGroup G]
local notation "B" => CyclotomicField q ℚ
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

theorem trivial (large : 2<q) (cop : q.Coprime (p-1)) (χ : Cl →* G)
    (kill : ∀ C, χ C ^ q=1) (fix : ∀ i : U, ∀ C, χ (action E (aut E (π₀ (i,1))) C)=χ C)
    (eig : ∀ i : V, ∀ C, χ (action E (aut E (π₀ (1,i))) C)=χ C^(i:ZMod q).val)
    (C : Cl) : χ C=1 := by
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={q}) ⟨q,rfl,large⟩
  have hz := IsCyclotomicExtension.zeta_spec q ℚ B
  let f := embed E hz (xi_primitive E h)
  let _ : Algebra B E := f.toAlgebra
  let _ := IsCyclotomicExtension.isAbelianGalois {p*q} ℚ E
  let _ := IsGalois.tower_top_of_isGalois ℚ B E
  have deg : Module.finrank B E=p-1 := by
    have e := Module.finrank_mul_finrank ℚ B E
    rw [IsCyclotomicExtension.Rat.finrank q B,IsCyclotomicExtension.Rat.finrank (p*q) E,
      Nat.totient_mul ((Nat.coprime_primes hp.out hq.out).mpr h.ne.symm),
      Nat.totient_prime hp.out,Nat.mul_comm (p-1)] at e
    exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hq.out.pos) e
  obtain ⟨i,hi⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=U)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hi
  have gen : IsPrimitiveRoot ((i:ZMod p).val:ZMod p) (p-1) := by
    rw [ZMod.natCast_zmod_val]
    exact IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hi)
  let τ : Gal(E/B) := { aut E (π₀ (i,1)) with commutes' := fixes E h hz f i }
  have raised : τ (VariableAwayFields.z E h)=(VariableAwayFields.z E h)^(i:ZMod p).val :=
    left E h i 1 (z_primitive E h).pow_eq_one
  refine VariableOrbitRayOneDescent.detect χ (show q.Coprime (Module.finrank B E) by rw [deg];exact cop)
    kill (VariableOrbitRayOneDescent.invariant χ deg (z_primitive E h) gen τ raised (fix i)) ?_ C
  let ψ := χ.comp (ClassGroup.extendedHom (𝓞 B) (𝓞 E))
  have own (u : V) (D : ClassGroup (𝓞 B)) : ψ (action B (aut B u) D)=ψ D^(u:ZMod q).val := by
    have e := VariableOrbitRayOneExtend.commute (E:=E)
      (aut B u) (aut E (π₀ (1,u))) (commute E h hz f 1 u) D
    exact (congrArg χ e).trans (eig u _)
  exact VariableOrbitShiftTeich.trivial hz large ψ (fun D => kill _) own

#print axioms trivial

end
end Proofs.Beal.VariableOrbitShiftExtend
