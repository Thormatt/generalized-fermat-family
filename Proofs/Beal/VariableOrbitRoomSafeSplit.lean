module

public import Proofs.Beal.VariableOrbitRoomRationalSign
import Mathlib.Tactic

/-! # The CRT components of a singular residue character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeSplit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableAwayFields (Range exponent residue_square)
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitCMKernel (kernel x delta)
open VariableOrbitCompositeProjection (pair spec)
open VariableOrbitCMLineQuadratic (lift)
open VariableOrbitCMWeightIndex (right right_neg)
open VariableWitt (W ρ)
open scoped Classical
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)
    {K : Type*} [Field K] [CharP K q]
local notation "N" => (p*q)
local notation "U" => (ZMod (p*q))ˣ
local notation "P" => (ZMod p)ˣ
local notation "Q" => (ZMod q)ˣ
local notation "D" => DirichletCharacter (W q K) N
local notation "ι" => ZMod.castHom (dvd_refl q) K
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000

def residue (χ : D) : U →* K :=
  (ρ q K).toMonoidHom.comp (χ.toMonoidHom.comp (Units.coeHom _))

def value (η : U →* K) (t : U → ℤ) : K := ∑ u : U, (t u:K) * η u

theorem singular [Finite K] (χ : D) (t : U → ℤ) :
    (q:W q K) ∣ VariableOrbitRoomSplitProduct.eig t χ ↔ value (residue χ) t = 0 := by
  rw [←VariableWitt.kernel]
  simp only [VariableOrbitRoomSplitProduct.eig,map_sum,map_mul,map_intCast]
  rfl

variable (η : (ZMod (p*q))ˣ →* K)

include h in
omit [CharP K q] in
theorem components (a : P) (b : Q) :
    η (pair h.ne.symm (a,b)) = (η.comp (lift h)) a * (η.comp (right h)) b := by
  have e : pair h.ne.symm (a,b) = lift h a * right h b := by
    change _ = pair h.ne.symm (a,1) * pair h.ne.symm (1,b)
    rw [← map_mul]
    simp
  rw [e,map_mul]
  rfl

theorem power (ψ : Q →* K) :
    ∃ j : ℕ, j < q-1 ∧ ∀ v : Q, ψ v = ι (v:ZMod q)^j := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Q)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  have gen := IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
  have gen' := gen.map_of_injective (ι).injective
  let _ : NeZero (q-1) := ⟨(Nat.sub_pos_of_lt hq.out.one_lt).ne'⟩
  have pow : (ψ g)^(q-1) = 1 := by rw [←map_pow,←hg,pow_orderOf_eq_one,map_one]
  obtain ⟨j,lt,e⟩ := gen'.eq_pow_of_pow_eq_one pow
  refine ⟨j,lt,fun v => ?_⟩
  obtain ⟨i,_,r⟩ := gen.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one v.ne_zero)
  have z : g^i = v := Units.ext (by rw [Units.val_pow_eq_pow_val,r])
  rw [←z,map_pow,←e,Units.val_pow_eq_pow_val,map_pow,pow_right_comm]

theorem nontrivial (oq : Odd q) (χ : D) (bad : ¬VariableOrbitRoomRationalField.Rational χ) :
    ∃ a : P, ((residue χ).comp (lift h) a)^2 ≠ 1 := by
  by_contra! all
  apply bad
  intro u
  change (residue χ u)^q = residue χ u
  obtain ⟨⟨a,b⟩,rfl⟩ := (pair h.ne.symm).surjective u
  obtain ⟨j,_,e⟩ := power ((residue χ).comp (right h))
  rw [components h,e,mul_pow,pow_right_comm (ι (b:ZMod q)),←map_pow (ι),ZMod.pow_card]
  congr 1
  obtain ⟨d,hd⟩ := oq
  conv_lhs => arg 2; rw [hd]
  rw [pow_succ,pow_mul,all,one_pow,one_mul]

#print axioms singular
#print axioms components
#print axioms power
#print axioms nontrivial

end
end Proofs.Beal.VariableOrbitRoomSafeSplit
