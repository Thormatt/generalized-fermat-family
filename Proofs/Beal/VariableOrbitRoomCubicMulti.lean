module

public import Proofs.Beal.VariableOrbitRoomCubicShape
public import Proofs.Beal.VariableReverse
import Mathlib.Tactic

/-! # The padded parameters of four signed ratios -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicMulti
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableCusp
open VariableOrbitRoomCubicShape (D)

variable {R : Type*} [CommRing R]

def pair (a b : R) := Multiset.replicate 1 a + Multiset.replicate 1 (-b)

/-- Negative parameters realize the denominators without imposing
nonvanishing or distinctness assumptions on the eight entries. -/
def points (g : ℕ) (t s : Fin 4 → R) :=
  Multiset.replicate (2*g) (0:R) +
    (pair (t 0) (s 0) + pair (t 1) (s 1) + pair (t 2) (s 2) + pair (t 3) (s 3))

theorem card (g : ℕ) (t s : Fin 4 → R) : (points g t s).card = 2*g+8 := by
  simp only [points,pair,Multiset.card_add,Multiset.card_replicate]

theorem equation (g : ℕ) (t s : Fin 4 → R) : factors (points g t s) = D g t s := by
  simp only [D,points,pair,factors_add,factors_repeat,map_zero,sub_zero,map_neg,
    sub_neg_eq_add,pow_one]

theorem product {M : Type*} [CommGroup M] (g : ℕ) (t s : Fin 4 → R)
    {f : R → M} (zero : f 0 = 1) (neg : ∀ a, f (-a) = (f a)⁻¹) :
    ((points g t s).map f).prod = ∏ i, f (t i)/f (s i) := by
  simp only [points,pair,Multiset.map_add,Multiset.prod_add,Multiset.map_replicate,
    Multiset.prod_replicate,zero,one_pow,one_mul,pow_one,neg,Fin.prod_univ_succ,
    Fin.prod_univ_zero,mul_one,div_eq_mul_inv,mul_assoc]
  rfl

#print axioms card
#print axioms equation
#print axioms product

end
end Proofs.Beal.VariableOrbitRoomCubicMulti
