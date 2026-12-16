module

public import Proofs.Beal.VariableOrbitProgressionConvolution
public import Proofs.Beal.VariableOrbitFiveUnique
import Mathlib.Tactic

/-! # Real unit detection and the nonconstant even projector -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionReal
open Finset MonoidAlgebra VariableOrbitProgressionConvolution
open VariableOrbitProgressionDigits (data coordinate)
open VariableOrbitRayUnitFold (vector)
open VariableOrbitRayUnitDual (Dual)
open VariableFoldedMatrix (DigitData)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "F" => ZMod q
local notation "U" => (ZMod p)ˣ

theorem units (f : ZMod p → F) (hz : f 0 = 0) :
    ∑ i : ZMod p, f i = ∑ i : U, f (i:ZMod p) := by
  rw [←sub_zero (∑ i : ZMod p, f i),←hz,←sum_erase_eq_sub (mem_univ (0:ZMod p))]
  symm
  apply sum_bij (fun (i : U) _ => (i:ZMod p))
  · intro i _
    exact mem_erase.mpr ⟨i.ne_zero,mem_univ _⟩
  · intro i _ j _ e
    exact Units.ext e
  · intro x hx
    exact ⟨Units.mk0 x (mem_erase.mp hx).1,mem_univ _,rfl⟩
  · intro i _
    rfl

def restrict (L : ZMod p → F) : R p q := pack fun i => L i
def extend (g : R p q) (x : ZMod p) : F :=
  if h : x ≠ 0 then g.coeff (Units.mk0 x h) else 0

theorem restrict_extend (g : R p q) : restrict (extend g) = g := by
  apply MonoidAlgebra.ext
  ext i
  rw [restrict,coeff_pack,extend,dite_eq_left i.ne_zero,Units.mk0_val]

theorem T_zero (odd : Odd q) (g : R p q) (e : g*T p q=0) : ∑ x, extend g x = 0 := by
  have z := congrArg (fun f : R p q => f.coeff 1) e
  rw [sum_T,coeff_zero,Finsupp.zero_apply] at z
  rw [units _ (by simp [extend])]
  simpa only [extend,dite_eq_left (Units.ne_zero _),Units.mk0_val] using
    (mul_eq_zero.mp z).resolve_right (inv_ne_zero (neg_ne_zero.mpr (two_ne odd)))

theorem target (large : q < p) (j : U) :
    (P p q).coeff j⁻¹ = (if (j:ZMod p)=1 ∨ (j:ZMod p)= -1 then 1 else 0)-2*(-2:F)⁻¹ := by
  have ne : (1:ZMod p) ≠ -1 := by
    intro e
    have z : (2:ZMod p)=0 := by linear_combination e
    rw [←Nat.cast_two,ZMod.natCast_eq_zero_iff] at z
    exact Nat.not_dvd_of_pos_of_lt (by decide) (hq.out.two_le.trans_lt large) z
  have a : j⁻¹=1 ↔ (j:ZMod p)=1 := by rw [inv_eq_one,←Units.val_inj,Units.val_one]
  have b : j⁻¹= -1 ↔ (j:ZMod p)= -1 := by
    rw [inv_eq_iff_eq_inv,inv_neg,inv_one,←Units.val_inj,Units.val_neg,Units.val_one]
  simp only [coeff_P,a,b]
  split_ifs <;> grind

variable (large : q < p) (cls : (p:ZMod q)= -1) (odd : Odd q)
include large cls odd

theorem output {L : ZMod p → F} (hz : L 0 = 0) (j : U) :
    ∑ r : ZMod p, L r * vector (data large cls odd) (r*(j:ZMod p)) =
      (C p q * restrict L).coeff j⁻¹ := by
  rw [units _ (by rw [hz,zero_mul]),convolution]
  apply Fintype.sum_equiv ((Equiv.mulRight j).trans (Equiv.inv U))
  intro i
  change L (i:ZMod p)*vector (data large cls odd) ((i:ZMod p)*(j:ZMod p)) =
    (C p q).coeff (i*j)⁻¹ * (restrict L).coeff ((i*j)⁻¹⁻¹*j⁻¹)
  rw [inv_inv,mul_inv_cancel_right,C,restrict,coeff_pack,coeff_pack,coordinate,
    Units.val_inv_eq_inv_val,Units.val_mul,mul_comm]

omit large in
theorem center (f : R p q) (flat : ∃ b : F, ∀ j, f.coeff j=b) : f*T p q=f := by
  obtain ⟨b,h⟩ := flat
  apply MonoidAlgebra.ext
  ext j
  simp only [sum_T,h,sum_const,card_univ,nsmul_eq_mul,ZMod.card_units]
  rw [Nat.cast_sub hp.out.one_le,Nat.cast_one,cls,show (-1:F)-1= -2 by ring,
    mul_comm (-2:F) b,mul_assoc,mul_inv_cancel₀ (neg_ne_zero.mpr (two_ne odd)),mul_one]

omit large in
theorem product_zero : P p q*T p q=0 := by
  rw [P,sub_mul,add_mul,one_mul,z_T, mul_assoc, T_sq cls odd,two_mul,sub_self]

theorem recover {L : ZMod p → F} {b : F} (dual : Dual (vector (data large cls odd)) L b) :
    C p q ∣ P p q := by
  let f := C p q * restrict L - P p q
  have flat : f*T p q=f := by
    refine center cls odd f ⟨2*(-2:F)⁻¹-b,fun j => ?_⟩
    have e := dual.coeff (j⁻¹:U) (Units.ne_zero _)
    rw [output large cls odd dual.zero,inv_inv] at e
    have a := target large (j⁻¹)
    rw [inv_inv] at a
    dsimp only [f]
    rw [coeff_sub,Finsupp.sub_apply,e,a]
    ring
  refine ⟨restrict L * (1-T p q),?_⟩
  unfold f at flat
  rw [sub_mul,product_zero cls odd,sub_zero] at flat
  rw [←mul_assoc,mul_sub,mul_one,flat,sub_sub_cancel]

theorem make (dvd : C p q ∣ P p q) :
    ∃ L : ZMod p → F, Dual (vector (data large cls odd)) L (2*(-2:F)⁻¹) := by
  obtain ⟨f,e⟩ := dvd
  let g := f * (1-T p q)
  have hz : extend g 0 = 0 := by simp [extend]
  have eq : C p q*g=P p q := by
    unfold g
    rw [←mul_assoc,←e,mul_sub,mul_one,product_zero cls odd,sub_zero]
  refine ⟨extend g,hz,T_zero odd g ?_,fun x nx => ?_⟩
  · unfold g
    rw [mul_assoc,sub_mul,one_mul,T_sq cls odd,sub_self,mul_zero]
  · let j := Units.mk0 x nx
    exact (output large cls odd hz j).trans (by rw [restrict_extend,eq,target large];rfl)

theorem criterion :
    (∃ (D : DigitData p q) (L : ZMod p → F) (b : F), Dual (vector D) L b) ↔ C p q ∣ P p q := by
  constructor
  · rintro ⟨D,L,b,d⟩
    exact recover large cls odd (VariableOrbitFiveUnique.transfer large.ne (data large cls odd) D d)
  · intro dvd
    obtain ⟨L,t⟩ := make large cls odd dvd
    exact ⟨data large cls odd,L,2*(-2:F)⁻¹,t⟩

#print axioms output
#print axioms recover
#print axioms make
#print axioms criterion

end
end Proofs.Beal.VariableOrbitProgressionReal
