module

public import Proofs.Beal.VariableOrbitProjectPairedDivision
import Mathlib.Tactic

/-! # Global division without a branch power condition

Write q = 2n+1. The stripped representative has class xT with T
fixed by rotation. The n+1 copies of this graph and n copies of its
image under the involution represent x itself, since T is fixed by
the involution and T^q = 1. The field needed to split the two graphs
depends only on the two original degrees.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectRamified
open VariableCover VariableLocalization VariableOrbitProjectKernel
open VariableSplitThirdChain (D)
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500

theorem pair {J : Type*} [CommGroup J] {q : ℕ} {ρ j : J →* J}
    (c : Cyclic q 2 ρ j) {n : ℕ} (hn : q=2*n+1) {x T : J}
    (neg : norm j 2 x=1) (fix : ρ T=T) :
    x = (x*T)^(n+1) * (j (x*T))^n := by
  have jx : j x=x⁻¹ := by
    rw [step,step,zero,mul_one] at neg
    exact eq_inv_of_mul_eq_one_right neg
  obtain ⟨kill,jt⟩ := c.kernel T fix
  rw [map_mul,jx,jt,mul_pow,mul_pow,mul_mul_mul_comm,←pow_add,
    show n+1+n=q by omega,kill,mul_one,inv_pow,pow_succ',mul_assoc,mul_inv_cancel,mul_one]

variable {k : Type*} [Field k] [CharZero k] {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
    {β d : k} [IsDedekindDomain (Cover q d)]
local notation "J" => ClassGroup (Cover q d)

theorem divide (r : k) (hr : IsPrimitiveRoot r q) (hb : β^2=d) (ne : β≠0)
    (σ : k →+* k) (sd : σ d=d)
    (c : Cyclic q 2 (rotateClass r hr.pow_eq_one) (classMap q σ sd))
    (x : J) (neg : norm (classMap q σ sd) 2 x=1)
    (trivial : VariableSplitSigned.signedCharacter q hb ne x=1) :
    ∃ y, norm (classMap q σ sd) 2 y=1 ∧ D (rotateClass r hr.pow_eq_one) y=x := by
  have nd : d ≠ 0 := by rw [←hb]; exact pow_ne_zero _ ne
  obtain ⟨u,v,T,mon,deg,cn,cv,fix,eq⟩ := VariableOrbitProjectRemove.reduced r hr nd x
  obtain ⟨n,hn⟩ := (Fact.out : Odd q)
  have rep := pair c hn neg fix
  rw [eq] at rep
  obtain ⟨W,w⟩ := VariableOrbitProjectPairedDivision.ordinary r hr hb ne σ sd
    u v mon deg cn cv n x rep trivial
  exact VariableOrbitProjectNegative.lift (W:=W) c (VariableSplitLambdaCover.class_norm d r hr)
    neg (map_one _) (w.trans (mul_one x).symm)

#print axioms pair
#print axioms divide

end
end Proofs.Beal.VariableOrbitProjectRamified
