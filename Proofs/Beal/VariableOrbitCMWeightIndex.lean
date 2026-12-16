module

public import Proofs.Beal.VariableOrbitCMLineQuadratic
import Mathlib.Tactic

/-! # Even residue powers for the quadratic null character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMWeightIndex
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open VariableAwayFields (Range exponent)
open VariableOrbitCompositeProjection (pair spec)
open VariableOrbitCMKernel (kernel)
open VariableOrbitCMLine (zero)
open VariableOrbitCMLineSigns (signs)
open VariableOrbitCMLineQuadratic (legendre)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem power (ψ : (ZMod q)ˣ →* (ZMod q)ˣ) :
    ∃ j : ℕ, j < q-1 ∧ ∀ v, ψ v = v^j := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod q)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  have gen := IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
  have cover (v : (ZMod q)ˣ) : ∃ i : ℕ, i < q-1 ∧ g^i = v := by
    let _ : NeZero (q-1) := ⟨(Nat.sub_pos_of_lt hq.out.one_lt).ne'⟩
    obtain ⟨i,bnd,eq⟩ := gen.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one v.ne_zero)
    exact ⟨i,bnd,Units.ext (by rw [Units.val_pow_eq_pow_val,eq])⟩
  obtain ⟨j,low,hj⟩ := cover (ψ g)
  refine ⟨j,low,?_⟩
  intro v
  obtain ⟨i,_,rfl⟩ := cover v
  rw [map_pow,← hj,pow_right_comm]

variable (h : Range p q) (gcd : Nat.gcd (p-1) (q-1) = 2)
    (χ : (ZMod (p*q))ˣ →* (ZMod q)ˣ)
local notation "U" => (ZMod (p*q))ˣ

def right : (ZMod q)ˣ →* U where
  toFun v := pair h.ne.symm (1,v)
  map_one' := map_one (pair h.ne.symm)
  map_mul' a b := by rw [← map_mul]; simp

theorem right_neg : right h (-1) = -exponent h := by
  have eq : pair h.ne.symm (-1,-1) * pair h.ne.symm (-1,1) = right h (-1) := by
    rw [← map_mul]
    simp [right]
  rw [VariableOrbitCompositeProjection.neg,
    show pair h.ne.symm (-1,1) = exponent h by rfl,neg_one_mul] at eq
  exact eq.symm

theorem pure (oq : Odd q) (hz : zero (kernel h) χ) :
    ∃ j : ℕ, Even j ∧ j < q-1 ∧ ∀ v, χ (right h v) = v^j := by
  obtain ⟨j,bnd,hj⟩ := power (χ.comp (right h))
  refine ⟨j,?_,bnd,hj⟩
  let _ : Fact (2<q) := ⟨by have := hq.out.two_le; obtain ⟨c,hc⟩ := oq; omega⟩
  apply (neg_one_pow_eq_one_iff_even (R:=ZMod q) ZMod.neg_one_ne_one).mp
  have e := hj (-1)
  rw [MonoidHom.comp_apply,right_neg,(signs h oq χ hz).2.1] at e
  simpa only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one] using
    congrArg Units.val e.symm

include gcd in
theorem index (oq : Odd q) (hz : zero (kernel h) χ) :
    ∃ j : ℕ, Even j ∧ j < q-1 ∧ ∀ u : U, (χ u:ZMod q) =
      (legendreSym p ((u:ZMod (p*q)).val:ℤ) : ZMod q) *
        ((u:ZMod (p*q)).val:ZMod q)^j := by
  obtain ⟨j,ev,bnd,hj⟩ := pure h χ oq hz
  refine ⟨j,ev,bnd,?_⟩
  intro u
  obtain ⟨⟨a,b⟩,rfl⟩ := (pair h.ne.symm).surjective u
  have red : ZMod.unitsMap (dvd_mul_left q p) (pair h.ne.symm (a,1)) = 1 := by
    apply Units.ext
    rw [ZMod.unitsMap_val,ZMod.cast_eq_val,(spec h.ne.symm a 1).2]
  have val := legendre h gcd χ (signs h oq χ hz).2.2 _ red
  have eq : pair h.ne.symm (a,b) = pair h.ne.symm (a,1) * right h b := by
    change _ = _ * pair h.ne.symm (1,b)
    rw [← map_mul]
    simp
  have ls : legendreSym p ((pair h.ne.symm (a,1)).val.val:ℤ) =
      legendreSym p ((pair h.ne.symm (a,b)).val.val:ℤ) := by
    rw [legendreSym,legendreSym, Int.cast_natCast,Int.cast_natCast,
      (spec h.ne.symm a 1).1,(spec h.ne.symm a b).1]
  rw [(spec h.ne.symm a b).2,eq,map_mul,Units.val_mul,val,hj,Units.val_pow_eq_pow_val,
    ls,← eq]

#print axioms power
#print axioms pure
#print axioms index

end
end Proofs.Beal.VariableOrbitCMWeightIndex
