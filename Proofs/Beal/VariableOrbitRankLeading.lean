module

public import Proofs.Beal.VariableOrbitProjectSignal
public import Proofs.Beal.VariableSigned
import Mathlib.Tactic

/-! # Leading coefficients on the rational twist

A reading consists of a unit ratio representing the class, with both
entries congruent to one at depth q−1. The coefficient difference is
additive on products and depends only on the power class. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankLeading
noncomputable section

open VariableCover (PowerClasses powers)
open VariableOrbitProjectFrob (First distinguish)
open VariableOrbitProjectSignal (unit)
variable {R K k : Type*} [CommRing R] [Field K] [Field k] [Algebra R k]
    {q : ℕ} {red : R →+* K} {π : R} {z w : PowerClasses q k} {a b : K}
local notation "ι" => algebraMap R k

def Reads (q : ℕ) (red : R →+* K) (π : R) (z : PowerClasses q k) (a : K) : Prop :=
  ∃ (u : kˣ) (x y : R) (v t : K), QuotientGroup.mk' (powers q k) u=z ∧
    (u:k)=ι x/ι y ∧ First red (π^(q-1)) x v ∧ First red (π^(q-1)) y t ∧ v-t=a

namespace Reads
theorem one : Reads q red π (1 : PowerClasses q k) 0 :=
  ⟨1,1,1,0,0,map_one _,by rw [Units.val_one,map_one,div_one],
    First.one ..,First.one ..,sub_self _⟩

theorem inv (h : Reads q red π z a) : Reads q red π z⁻¹ (-a) := by
  obtain ⟨u,x,y,v,t,rfl,e,h,k,rfl⟩ := h
  exact ⟨u⁻¹,y,x,t,v,map_inv ..,by rw [Units.val_inv_eq_inv_val,e,inv_div],k,h,(neg_sub ..).symm⟩

variable (zero : red (π^(q-1))=0)
include zero

theorem mul (h : Reads q red π z a) (g : Reads q red π w b) :
    Reads q red π (z*w) (a+b) := by
  obtain ⟨u,x,y,v,t,rfl,e,m,n,rfl⟩ := h
  obtain ⟨u',x',y',v',t',rfl,e',m',n',rfl⟩ := g
  exact ⟨u*u',x*x',y*y',v+v',t+t',map_mul ..,
    by rw [Units.val_mul,e,e',div_mul_div_comm,map_mul,map_mul],
    m.mul m' zero,n.mul n' zero,by ring⟩

theorem pow (h : Reads q red π z a) (n : ℕ) : Reads q red π (z^n) (n • a) := by
  induction n with
  | zero => rw [pow_zero,zero_smul]; exact one
  | succ n ih => rw [pow_succ,succ_nsmul]; exact ih.mul zero h

theorem product {I : Type*} (s : Finset I) {f : I → PowerClasses q k} {v : I → K}
    (h : ∀ j ∈ s, Reads q red π (f j) (v j)) :
    Reads q red π (∏ j ∈ s, f j) (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).mul zero (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Reads

variable [hq : Fact q.Prime] [CharP K q] [IsDomain R] [IsLocalRing R]
    [IsIntegrallyClosed R] [IsFractionRing R k]
    (ker : ∀ x, red x=0 ↔ π ∣ x) (ram : π^(q-1) ∣ (q:R)) (nz : π≠0)

omit [CharP K q] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R] in
include ker in
theorem zero : red (π^(q-1))=0 := (ker _).mpr
  (dvd_pow_self _ (Nat.sub_pos_of_lt hq.out.one_lt).ne')

include ker ram nz
theorem Reads.trivial (h : Reads q red π (1 : PowerClasses q k) a) : a=0 := by
  obtain ⟨u,x,y,v,t,e,h,m,n,rfl⟩ := h
  refine sub_eq_zero.mpr (by_contra fun diff =>
    distinguish (L:=k) ker ram nz (unit (n.residue (zero ker))) m n diff ?_)
  obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff _).mp e
  change w^q=u at hw
  exact ⟨w,by rw [←Units.val_pow_eq_pow_val,hw,h]⟩

theorem Reads.unique (h : Reads q red π z a) (g : Reads q red π z b) : a=b := by
  have d := h.mul (zero ker) g.inv
  rw [mul_inv_cancel,←sub_eq_add_neg] at d
  exact sub_eq_zero.mp (d.trivial ker ram nz)

#print axioms Reads.one
#print axioms Reads.inv
#print axioms Reads.mul
#print axioms Reads.pow
#print axioms Reads.product
#print axioms Reads.trivial
#print axioms Reads.unique

end
end Proofs.Beal.VariableOrbitRankLeading
