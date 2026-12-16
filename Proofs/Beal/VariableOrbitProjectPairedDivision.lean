module

public import Proofs.Beal.VariableOrbitProjectPairedGraph
import Mathlib.Tactic

/-! # Rotation preimage from a paired ordinary representative -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectPairedDivision
open Polynomial VariableCover VariableMumford VariableGraph VariableLocalization
open VariableFunctionNormTransfer VariableOrbitProjectPairedRatio
open VariableSplitThirdChain (D D_apply)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

variable {k : Type*} [Field k] [CharZero k] {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
    {β d : k} [IsDedekindDomain (Cover q d)]
local notation "J" => ClassGroup (Cover q d)

theorem lift (r : k) (hr : IsPrimitiveRoot r q) (hb : β^2=d) (ne : β≠0)
    {L : Type*} [Field L] [Algebra k L] [FiniteDimensional k L] [CharZero L]
    (cop : (Module.finrank k L).Coprime q)
    {I : (Ideal (Cover q d))⁰} (fac : Factors L I)
    (trivial : VariableSplitSigned.signedCharacter q hb ne (ClassGroup.mk0 I)=1) :
    ∃ W : J, D (rotateClass r hr.pow_eq_one) W = ClassGroup.mk0 I := by
  let i := algebraMap k L
  obtain ⟨p,s,np,span,ep,points⟩ := fac
  have ratio := signed hb ne np span ep points trivial
  refine lift_from_extension (l:=L) d r hr I p np span cop ?_
  rw [ep]
  exact VariableOrbitProjectOrdinates.split (i β) (i r) (hr.map_of_injective i.injective)
    (by rw [←map_pow,hb]) points ratio

theorem ordinary (r : k) (hr : IsPrimitiveRoot r q) (hb : β^2=d) (ne : β≠0)
    (σ : k →+* k) (sd : σ d=d) (u v : k[X]) (mon : u.Monic)
    (deg : u.natDegree ≤ q/2) (cn : u.eval 0 ≠ 0) (cv : u ∣ branchPolynomial q (-d) - v^2)
    (n : ℕ) (x : J) (eq : x = (ClassGroup.mk0 (graphIdeal q d u v))^(n+1) *
      (classMap q σ sd (ClassGroup.mk0 (graphIdeal q d u v)))^n)
    (trivial : VariableSplitSigned.signedCharacter q hb ne x=1) :
    ∃ W : J, D (rotateClass r hr.pow_eq_one) W = x := by
  have nd : d ≠ 0 := by rw [←hb]; exact pow_ne_zero _ ne
  obtain ⟨I,fac,repr⟩ := VariableOrbitProjectPairedGraph.paired σ sd nd u v mon cn cv n
  rw [eq,←repr] at trivial ⊢
  exact lift r hr hb ne (VariableOrbitProjectPairedGraph.coprime σ u deg) fac trivial

#print axioms lift
#print axioms ordinary

end
end Proofs.Beal.VariableOrbitProjectPairedDivision
