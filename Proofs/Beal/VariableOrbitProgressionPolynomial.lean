module

public import Proofs.Beal.VariableOrbitProgressionProduct
public import Proofs.Beal.VariableOrbitFivePeriod
import Mathlib.Tactic

/-! # One cyclic polynomial for every right prime at reciprocal conductors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionPolynomial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitProgressionConvolution (R A B T)
open VariableOrbitProgressionMixed (weights)
open VariableOrbitProgressionProduct (H mixed)
open VariableOrbitGroupPolynomial (repr ev ev_repr)
open VariableOrbitFivePeriod (Stable)
open VariableOrbitProgressionFamily (Linear)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ

def F (q : ℕ) [Fact q.Prime] (g : U) : (ZMod q)[X] :=
  repr (p-1) g (A p q) * (∏ t ∈ weights q, repr (p-1) g (B p q t)) +
  repr (p-1) g (VariableOrbitProgressionConvolution.C p q) *
    (1-repr (p-1) g (T p q)) + repr (p-1) g (T p q)

theorem stable (q : ℕ) [Fact q.Prime] (g : U) : Stable g (p-1) (F q g) := by
  have pow : g^(p-1) = 1 := by rw [←ZMod.card_units];exact pow_card_eq_one
  have pos : 0 < p-1 := Nat.sub_pos_of_lt hp.out.one_lt
  unfold F
  exact (((Stable.row pow pos _).mul _).add ((Stable.row pow pos _).mul _)).add
    (Stable.row pow pos _)

theorem evaluate (g : U) (hg : orderOf g=p-1) : ev g (F q g) = H p q := by
  simp only [F,map_add,map_mul,map_sub,map_one,map_prod,
    ev_repr hg (ZMod.card_units p),H,mixed]

theorem raw (g : U) :
    IsCoprime (F q g) (X^(p-1)-1) ↔ orderOf g=p-1 ∧ IsUnit (H p q) := by
  constructor
  · intro h
    have hg := (stable q g).order (ZMod.card_units p) h
    refine ⟨hg,?_⟩
    rw [←evaluate g hg]
    exact (VariableOrbitGroupCoprime.test hg (ZMod.card_units p) _).mp h
  rintro ⟨hg,h⟩
  rw [VariableOrbitGroupCoprime.test hg (ZMod.card_units p),evaluate g hg]
  exact h

variable (large : q<p) (cls : (p:ZMod q)= -1) (odd : Odd q)
include large cls odd

theorem criterion (g : U) :
    IsCoprime (F q g) (X^(p-1)-1) ↔ orderOf g=p-1 ∧ Linear p q := by
  rw [raw,VariableOrbitProgressionProduct.criterion large cls odd]

theorem gcd_criterion (g : U) :
    normalize (EuclideanDomain.gcd (F q g) (X^(p-1)-1))=1 ↔
    orderOf g=p-1 ∧ Linear p q := by
  rw [normalize_eq_one,EuclideanDomain.gcd_isUnit_iff,criterion large cls odd]

theorem exact_test : (∃ g : U, IsCoprime (F q g) (X^(p-1)-1)) ↔ Linear p q := by
  constructor
  · rintro ⟨g,test⟩
    exact ((criterion large cls odd g).mp test).2
  intro h
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=U)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  exact ⟨g,(criterion large cls odd g).mpr ⟨hg,h⟩⟩

#print axioms stable
#print axioms evaluate
#print axioms raw
#print axioms criterion
#print axioms gcd_criterion
#print axioms exact_test

end
end Proofs.Beal.VariableOrbitProgressionPolynomial
