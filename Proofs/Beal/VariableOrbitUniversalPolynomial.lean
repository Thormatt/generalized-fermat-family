module

public import Proofs.Beal.VariableOrbitUniversalProduct
public import Proofs.Beal.VariableOrbitUniversalOrder
public import Proofs.Beal.VariableOrbitFivePeriod
import Mathlib.Tactic

/-! # A cyclic gcd criterion in both prime orderings with no residue condition -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalPolynomial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitUniversalAlgebra (A B T)
open VariableOrbitProgressionMixed (weights)
open VariableOrbitUniversalProduct (H mixed)
open VariableOrbitGroupPolynomial (repr ev ev_repr)
open VariableOrbitFivePeriod (Stable)
open VariableOrbitProgressionFamily (Linear)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ

def core (q : ℕ) [Fact q.Prime] (g : U) : (ZMod q)[X] :=
  repr (p-1) g (A p q) * (∏ t ∈ weights q, repr (p-1) g (B p q t)) +
  repr (p-1) g (VariableOrbitUniversalAlgebra.C p q) *
    (1-repr (p-1) g (T p q)) + repr (p-1) g (T p q)

theorem stable (q : ℕ) [Fact q.Prime] (g : U) : Stable g (p-1) (core q g) := by
  have pow : g^(p-1) = 1 := by rw [←ZMod.card_units];exact pow_card_eq_one
  have pos : 0 < p-1 := Nat.sub_pos_of_lt hp.out.one_lt
  unfold core
  exact (((Stable.row pow pos _).mul _).add ((Stable.row pow pos _).mul _)).add
    (Stable.row pow pos _)

theorem evaluate (g : U) (hg : orderOf g=p-1) : ev g (core q g) = H p q := by
  simp only [core,map_add,map_mul,map_sub,map_one,map_prod,
    ev_repr hg (ZMod.card_units p),H,mixed]

theorem raw (g : U) :
    IsCoprime (core q g) (X^(p-1)-1) ↔ orderOf g=p-1 ∧ IsUnit (H p q) := by
  constructor
  · intro h
    have hg := (stable q g).order (ZMod.card_units p) h
    refine ⟨hg,?_⟩
    rw [←evaluate g hg]
    exact (VariableOrbitGroupCoprime.test hg (ZMod.card_units p) _).mp h
  rintro ⟨hg,h⟩
  rw [VariableOrbitGroupCoprime.test hg (ZMod.card_units p),evaluate g hg]
  exact h

/-- The scalar closes the case where the group order vanishes in the
coefficient field. No dual can then have the required total. -/
def F (q : ℕ) [Fact q.Prime] (g : U) : (ZMod q)[X] :=
  C ((p:ZMod q)-1) * core q g

variable (ne : p≠q) (large : 2<p) (odd : Odd q)
include ne large odd

theorem criterion (g : U) :
    IsCoprime (F q g) (X^(p-1)-1) ↔ orderOf g=p-1 ∧ Linear p q := by
  by_cases cls : (p:ZMod q)=1
  · constructor
    · intro d
      rw [F,cls,sub_self,map_zero,zero_mul,isCoprime_zero_left] at d
      have u := d.map (evalRingHom (1:ZMod q))
      simp at u
    rintro ⟨_,l⟩
    exact (VariableOrbitUniversalOrder.necessary large odd l cls).elim
  have un := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr cls)).map (C (R:=ZMod q))
  rw [F,isCoprime_mul_unit_left_left un,raw,VariableOrbitUniversalProduct.criterion ne large cls odd]

theorem gcd_criterion (g : U) :
    normalize (EuclideanDomain.gcd (F q g) (X^(p-1)-1))=1 ↔
    orderOf g=p-1 ∧ Linear p q := by
  rw [normalize_eq_one,EuclideanDomain.gcd_isUnit_iff,criterion ne large odd]

theorem exact_test : (∃ g : U, IsCoprime (F q g) (X^(p-1)-1)) ↔ Linear p q := by
  constructor
  · rintro ⟨g,test⟩
    exact ((criterion ne large odd g).mp test).2
  intro h
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=U)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  exact ⟨g,(criterion ne large odd g).mpr ⟨hg,h⟩⟩

#print axioms stable
#print axioms evaluate
#print axioms raw
#print axioms criterion
#print axioms gcd_criterion
#print axioms exact_test

end
end Proofs.Beal.VariableOrbitUniversalPolynomial
