module

public import Proofs.Beal.VariableOrbitShiftRealAnnihilate
public import Proofs.Beal.VariableOrbitShiftTransfer
import Mathlib.Tactic

/-! # Remove the constant character by translation and descent -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftInvariant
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
open VariableOrbitBernoulliFinite (row)
open VariableOrbitShiftRealCoefficient (C)
open Finset Multiplicative

theorem constant (odd : Odd q) (cop : (p:ZMod q)≠1)
    (f : U → ZMod q)
    (kill : ∀ k : U, k≠ -1 → ∀ b : U, ∑ i : U, C h.ne.symm k i * f (i⁻¹*b)=0)
    (even : ∀ i, f (-i)=f i)
    (dvd : row p q (q-1) ∣ VariableOrbitUniversalAlgebra.P p q) (j : U) : f j=f 1 := by
  let g : U → ZMod q := fun i => f (i*j)-f i
  have norm : ∑ i, g i=0 := by
    simp only [g,sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.mulRight j) f)
  have zero (k : U) (ne : k≠ -1) (b : U) :
      ∑ i : U, C h.ne.symm k i * g (i⁻¹*b)=0 := by
    simp only [g,mul_sub,sum_sub_distrib,mul_assoc,kill k ne,sub_self]
  have sym (i : U) : g (-i)=g i := by simp only [g,neg_mul,even]
  have eq := VariableOrbitShiftRealAnnihilate.trivial h.ne.symm odd cop g norm zero sym dvd 1
  simpa only [g,one_mul,sub_eq_zero] using eq

open VariableOrbitShiftTransfer (values)

theorem trivial (large : 2<q) (odd : Odd q) (cop : (p:ZMod q)≠1)
    (cp : q.Coprime (p-1))
    (dvd : row p q (q-1) ∣ VariableOrbitUniversalAlgebra.P p q)
    (χ : Cl →* Multiplicative (ZMod q))
    (fix : ∀ D, χ (action E (aut E (π₀ (-1,1))) D)=χ D)
    (eig : ∀ v : V, ∀ D, χ (action E (aut E (π₀ (1,v))) D)=(χ D)^(v:ZMod q).val)
    (D : Cl) : χ D=1 := by
  apply VariableOrbitShiftExtend.trivial E h large cp χ _ _ eig D
  · intro X
    apply toAdd.injective
    rw [toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,toAdd_one]
  intro j X
  have e := constant h odd cop (values E h χ X)
    (VariableOrbitShiftTransfer.rows E h χ eig X) (VariableOrbitShiftTransfer.even E h χ fix X) dvd j
  have one : π₀ (1,1)=1 := map_one (pair h.ne.symm)
  unfold values at e
  rw [one,map_one,map_one] at e
  exact toAdd.injective e

#print axioms constant
#print axioms trivial

end
end Proofs.Beal.VariableOrbitShiftInvariant
