module

public import Proofs.Beal.VariableOrbitMassIntegral
public import Proofs.Beal.VariableOrbitReverseResultant
import Mathlib.Tactic

/-! # Nonzero resultants on every divisor of the odd character locus -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassNonzero
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitMassIntegral (F)
open VariableOrbitBridgeHeight (scale)
open VariableOrbitBernoulliRows (form oddPart)
variable {p n d : ℕ} [hp : Fact p.Prime] {g : (ZMod p)ˣ}

def Norm (g : (ZMod p)ˣ) (n d : ℕ) : ℤ := resultant (X^d+1) (F g n)

theorem nonzero (large : 2<p) (gen : orderOf g=p-1) (odd : Odd n)
    (sub : ∃ m : ℕ, Odd m ∧ (p-1)/2=d*m) : Norm g n d≠0 := by
  intro zero
  let φ := Int.castRingHom ℚ
  have dm (w : ℤ[X]) : (w.map φ).natDegree = w.natDegree :=
    natDegree_map_eq_of_injective (show Function.Injective φ from Int.cast_injective) w
  have eq : resultant ((X^d+1 : ℤ[X]).map φ) ((F g n).map φ)=0 := by
    rw [dm,dm,resultant_map_map]
    exact (congrArg φ zero).trans (map_zero _)
  apply (resultant_eq_zero_iff.mp eq).2
  rw [Polynomial.map_add,Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X,
    show φ=Int.castRingHom ℚ from rfl,VariableOrbitMassIntegral.rational g odd.pos]
  have old := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ (oddPart p) (form g n)).mp
    (VariableOrbitReverseResultant.coprime large gen odd)
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).mpr
  intro z
  by_cases vanish : aeval z (X^d+1:ℚ[X])=0
  · obtain ⟨m,mo,shape⟩ := sub
    simp only [map_add,map_pow,aeval_X,map_one,add_eq_zero_iff_eq_neg] at vanish
    have hz : aeval z (oddPart p)=0 := by
      rw [oddPart,shape,map_add,map_pow,aeval_X,map_one,pow_mul,vanish,mo.neg_one_pow,neg_add_cancel]
    have live := (old z).resolve_left (not_not.mpr hz)
    have hn := odd.pos
    have ps : 0 < scale p n := by unfold scale; have := hp.out.pos; positivity
    right
    rw [map_mul,aeval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr (Nat.cast_ne_zero.mpr ps.ne')) live
  exact Or.inl vanish

#print axioms nonzero

end
end Proofs.Beal.VariableOrbitMassNonzero
