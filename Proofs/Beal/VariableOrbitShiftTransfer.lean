module

public import Proofs.Beal.VariableOrbitShiftRealCoefficient
public import Proofs.Beal.VariableOrbitShiftExtend
import Mathlib.Tactic

/-! # Translate the mixed Jacobi products to weight-one rows -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftTransfer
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
set_option maxHeartbeats 2800000
set_option maxRecDepth 9000
open VariableOrbitCompositeMixed (lower)
open VariableOrbitShiftRealCoefficient (C)
open Finset Multiplicative
local notation "G" => Multiplicative (ZMod q)
variable (χ : ClassGroup (𝓞 E) →* Multiplicative (ZMod q))

def values (h₀ : VariableAwayFields.Range p q) (χ₀ : Cl →* Multiplicative (ZMod q)) (D : Cl) (i : U) : ZMod q := toAdd (χ₀ (action E (aut E ((pair h₀.ne.symm) (i,1))) D))

theorem rows (eig : ∀ v : V, ∀ D : ClassGroup (𝓞 E), χ (action E (aut E ((pair h.ne.symm) (1,v))) D)=(χ D)^(v:ZMod q).val)
    (D : Cl) (k : U) (ne : k ≠ -1) (b : U) :
    ∑ i : U, C h.ne.symm k i * values E h χ D (i⁻¹*b) = 0 := by
  have neq : (pair h.ne.symm) (k,1)≠ -1 := fun eq => ne (congrArg Prod.fst
    ((pair h.ne.symm).injective (eq.trans (VariableOrbitCompositeProjection.neg h.ne.symm).symm)))
  have large := h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)
  let _ := IsCyclotomicExtension.Rat.isCMField E (S:={p*q}) ⟨p*q,rfl,large⟩
  have root := VariableAwayFields.product_primitive E h (z_primitive E h) (xi_primitive E h)
  have e := congrArg (fun d => toAdd (χ d))
    (VariableOrbitCompositeGlobal.translated E root large D ((pair h.ne.symm) (k,1)) neq ((pair h.ne.symm) (b,1)))
  simp only [map_prod,toAdd_prod,map_one,toAdd_one] at e
  rw [←e,←Fintype.sum_ite_mem (lower ((pair h.ne.symm) (k,1))),
    ←Equiv.sum_comp (pair h.ne.symm).toEquiv,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [C,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  change _ = if (pair h.ne.symm) (i,v) ∈ lower ((pair h.ne.symm) (k,1)) then
    toAdd (χ (action E (aut E ((pair h.ne.symm) (b,1)*((pair h.ne.symm) (i,v))⁻¹)) D)) else 0
  split
  · have factor : (pair h.ne.symm) (b,1)*((pair h.ne.symm) (i,v))⁻¹ = (pair h.ne.symm) (1,v⁻¹)*(pair h.ne.symm) (i⁻¹*b,1) := by
      rw [←map_inv,←map_mul,←map_mul]
      exact congrArg (pair h.ne.symm) (Prod.ext ((mul_comm b i⁻¹).trans (one_mul _).symm)
        ((one_mul v⁻¹).trans (mul_one _).symm))
    rw [factor,map_mul,map_mul,MulAut.mul_apply,eig,toAdd_pow,nsmul_eq_mul,
      ZMod.natCast_zmod_val,Units.val_inv_eq_inv_val]
    rfl
  · rw [zero_mul]

theorem even (fix : ∀ D : ClassGroup (𝓞 E), χ (action E (aut E ((pair h.ne.symm) (-1,1))) D)=χ D)
    (D : Cl) (i : U) : values E h χ D (-i)=values E h χ D i := by
  unfold values
  rw [show (-i,(1:V))=((-1:U),1)*(i,1) by ext <;> simp,
    map_mul,map_mul,map_mul,MulAut.mul_apply,fix]

#print axioms rows
#print axioms even

end
end Proofs.Beal.VariableOrbitShiftTransfer
