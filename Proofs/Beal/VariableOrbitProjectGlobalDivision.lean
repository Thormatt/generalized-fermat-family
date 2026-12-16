module

public import Proofs.Beal.VariableOrbitProjectRatio
public import Proofs.Beal.VariableOrbitProjectNegative
public import Proofs.Beal.VariableSplitLambdaCover
import Mathlib.Tactic

/-! # Rotation division on the negative subgroup of the split curve

The effective graph has degree at most q/2. Its ordinary part therefore
splits over a constant extension of degree coprime to q. Norm transfer
returns a division over the original field up to a fixed class. The
negative projection then removes that correction.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectGlobalDivision
open Polynomial VariableCover VariableMumford VariableGraph VariableFunctionNormTransfer
open VariableOrbitProjectKernel (Cyclic norm)
open VariableSplitThirdChain (D)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

variable {k : Type*} [Field k] [CharZero k] {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
    {β d : k} [IsDedekindDomain (Cover q d)]
local notation "J" => ClassGroup (Cover q d)

theorem ordinary (r : k) (hr : IsPrimitiveRoot r q) (hb : β^2=d) (ne : β≠0)
    (u v : k[X]) (mon : u.Monic) (deg : u.natDegree ≤ q/2)
    (cn : u.eval 0 ≠ 0) (cv : u ∣ branchPolynomial q (-d) - v^2)
    (trivial : VariableSplitSigned.signedCharacter q hb ne
      (ClassGroup.mk0 (graphIdeal q d u v))=1) :
    ∃ W : J, W / rotateClass r hr.pow_eq_one W = ClassGroup.mk0 (graphIdeal q d u v) := by
  classical
  let L := u.SplittingField
  let i := algebraMap k L
  have nd : d ≠ 0 := by rw [←hb]; exact pow_ne_zero _ ne
  obtain ⟨p,np,span,ep⟩ := norm_polynomial L nd u v mon cv (SplittingField.splits u)
  have points : ∀ a ∈ (u.map i).roots, a ≠ 0 ∧ a^q = (v.map i).eval a ^ 2 - i d :=
    fun _ ha => root_condition L u v mon cv cn ha
  have ratio := VariableOrbitProjectRatio.signed hb ne np span ep points trivial
  refine lift_from_extension (l:=L) d r hr (graphIdeal q d u v) p np span
    (genus_coprime u deg) ?_
  rw [ep]
  exact VariableKernel.split_norm_of_ratio (i d) (i β) (i r)
    (hr.map_of_injective i.injective) (by rw [←map_pow,hb]) _ _ points ratio

/-- The branch correction is fixed under rotation and hence under j. -/
theorem divide_power (r : k) (hr : IsPrimitiveRoot r q) (hb : β^2=d) (ne : β≠0)
    (power : ∃ z : k, z^q = (2*β)^2) {j : J →* J}
    (c : Cyclic q 2 (rotateClass r hr.pow_eq_one) j) (x : J) (neg : norm j 2 x=1)
    (trivial : VariableSplitSigned.signedCharacter q hb ne x=1) :
    ∃ y, norm j 2 y=1 ∧ D (rotateClass r hr.pow_eq_one) y=x := by
  have nd : d ≠ 0 := by rw [←hb]; exact pow_ne_zero _ ne
  obtain ⟨u,v,T,mon,deg,cn,cv,fix,eq⟩ := VariableOrbitProjectRemove.reduced r hr nd x
  have t := VariableOrbitProjectBranch.trivial r hr hb ne power fix
  obtain ⟨W,hW⟩ := ordinary r hr hb ne u v mon deg cn cv
    (by rw [←eq,map_mul,trivial,t]; exact one_mul (1 : PowerClasses q k))
  refine VariableOrbitProjectNegative.lift (W:=W) c (VariableSplitLambdaCover.class_norm d r hr)
    neg (c.kernel T fix).2 ?_
  rw [VariableSplitThirdChain.D_apply,hW,eq]

theorem divide (r : k) (hr : IsPrimitiveRoot r q) (hb : β^2=d) (ne : β≠0)
    (one : 2*β=1) {j : J →* J}
    (c : Cyclic q 2 (rotateClass r hr.pow_eq_one) j) (x : J) (neg : norm j 2 x=1)
    (trivial : VariableSplitSigned.signedCharacter q hb ne x=1) :
    ∃ y, norm j 2 y=1 ∧ D (rotateClass r hr.pow_eq_one) y=x :=
  divide_power r hr hb ne ⟨1,by rw [one,one_pow,one_pow]⟩ c x neg trivial

#print axioms ordinary
#print axioms divide_power
#print axioms divide
end
end Proofs.Beal.VariableOrbitProjectGlobalDivision
