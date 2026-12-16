module

public import Proofs.Beal.VariableOrbitProjectRamified
public import Proofs.Beal.VariableOrbitProjectCover
import Mathlib.Tactic

/-! # Division on the invariant classes when the involution exchanges the branches -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankPositiveKernel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableCover VariableMumford VariableGraph VariableLocalization
open VariableFunctionNormTransfer VariableOrbitProjectPairedRatio VariableOrbitProjectPairedGraph
open VariableOrbitProjectKernel
open VariableSplitThirdChain (D)
open VariableSplitStable (generator)
open VariableSplitFactor (at_branch)
open scoped nonZeroDivisors
variable {k : Type*} [Field k] [CharZero k] {q : ℕ} [Fact q.Prime]
    {β d : k} [IsDedekindDomain (Cover q d)]
local notation "J" => ClassGroup (Cover q d)
section
variable (σ : k →+* k) (sd : σ d=d)
local notation "M" => classMap q σ sd

theorem paired (nd : d ≠ 0) (u v : k[X]) (mon : u.Monic) (cn : u.eval 0 ≠ 0)
    (cv : u ∣ branchPolynomial q (-d) - v^2) :
    ∃ I : (Ideal (Cover q d))⁰, Factors (u*u.map σ).SplittingField I ∧
      ClassGroup.mk0 I = (ClassGroup.mk0 (graphIdeal q d u v)) *
        (M (ClassGroup.mk0 (graphIdeal q d u v))) := by
  classical
  let L := (u*u.map σ).SplittingField
  let i := algebraMap k L
  have sp : ((u*u.map σ).map i).Splits := SplittingField.splits _
  rw [Polynomial.map_mul] at sp
  obtain ⟨s,t⟩ := (splits_mul (mon.map i).ne_zero ((mon.map σ).map i).ne_zero).mp sp
  have cn' : (u.map σ).eval 0 ≠ 0 := by
    rw [←map_zero σ,eval_map_apply]
    exact σ.injective.ne cn
  have cv' : u.map σ ∣ branchPolynomial q (-d) - (v.map σ)^2 := by
    simpa only [coe_mapRingHom,Polynomial.map_sub,Polynomial.map_pow,branchPolynomial,
      Polynomial.map_X,map_C,map_neg,Polynomial.map_neg,sd] using map_dvd (mapRingHom σ) cv
  have f := factors L nd u v mon cn cv s
  have g := factors L nd (u.map σ) (v.map σ) (mon.map σ) cn' cv' t
  have eq : M (ClassGroup.mk0 (graphIdeal q d u v)) =
      ClassGroup.mk0 (graphIdeal q d (u.map σ) (v.map σ)) := by
    rw [classMap,ClassGroup.map_mk0]
    exact congrArg ClassGroup.mk0 (Subtype.ext (graph_map σ sd u v))
  refine ⟨_,f.mul g,?_⟩
  rw [map_mul,eq]


variable [ho : Fact (Odd q)]

theorem cyclic (hb : β^2=d) (ne : β≠0) (r : k) (hr : IsPrimitiveRoot r q)
    (anti : σ β= -β) (rot : σ r=r) (per : ∀ x, σ^[2] x=x) :
    Cyclic q 2 (rotateClass (d:=d) r hr.pow_eq_one) M⁻¹ := by
  refine ⟨ho.out.coprime_two_right,?_,?_,?_⟩
  · intro x
    change (M (M x)⁻¹)⁻¹=x
    rw [map_inv,inv_inv]
    exact VariableOrbitProjectCover.periodic σ sd per x
  · intro x
    change rotateClass r hr.pow_eq_one (M x)⁻¹ = (M (rotateClass r hr.pow_eq_one x))⁻¹
    rw [map_inv,rotate_commutes q σ sd r hr.pow_eq_one r hr.pow_eq_one rot]
  intro P hp
  obtain ⟨n,rfl⟩ := VariableSplitTorsion.fixed_power r hr hb ne P hp
  have gen : M (generator q β hb)=(generator q β hb)⁻¹ := by
    exact (point_class_map q σ sd 0 β (at_branch q hb) 0 (-β)
      (by rw [neg_sq];exact at_branch q hb) (map_zero σ) anti).trans
        (point_inverse 0 β (at_branch q hb) ne)
  refine ⟨?_,?_⟩
  · exact (map_zpow (powMonoidHom q) (generator q β hb) n).trans
      (by change (generator q β hb ^ q)^n=1;rw [VariableSplitTorsion.killed r hr hb,one_zpow])
  change (M (generator q β hb ^ n))⁻¹=_
  rw [map_zpow,gen,inv_zpow,inv_inv]

end
variable [ho : Fact (Odd q)]

/-- The equal-weight product represents the square of the target class.
Division of the qth power then recovers the target itself. -/
theorem divide (r : k) (hr : IsPrimitiveRoot r q) (hb : β^2=d) (ne : β≠0)
    (σ : k →+* k) (sd : σ d=d)
    (c : Cyclic q 2 (rotateClass r hr.pow_eq_one) (classMap q σ sd)⁻¹)
    (x : J) (neg : norm (classMap q σ sd)⁻¹ 2 x=1)
    (trivial : VariableSplitSigned.signedCharacter q hb ne x=1) :
    ∃ y, norm (classMap q σ sd)⁻¹ 2 y=1 ∧ D (rotateClass r hr.pow_eq_one) y=x := by
  have nd : d ≠ 0 := by rw [←hb];exact pow_ne_zero _ ne
  obtain ⟨u,v,T,mon,deg,cn,cv,fix,eq⟩ := VariableOrbitProjectRemove.reduced r hr nd x
  have jx : classMap q σ sd x=x := by
    rw [step,step,zero,mul_one] at neg
    exact inv_injective (eq_inv_of_mul_eq_one_right neg)
  have jt : classMap q σ sd T=T⁻¹ := by
    apply inv_injective
    rw [inv_inv]
    exact (c.kernel T fix).2
  obtain ⟨I,fac,repr⟩ := paired σ sd nd u v mon cn cv
  rw [←eq,map_mul,jx,jt,mul_mul_mul_comm,mul_inv_cancel,mul_one,←sq] at repr
  obtain ⟨W,w⟩ := VariableOrbitProjectPairedDivision.lift r hr hb ne
    (VariableOrbitProjectPairedGraph.coprime σ u deg) fac (by rw [repr,map_pow,trivial,one_pow])
  have orb := VariableSplitLambdaCover.class_norm d r hr
  obtain ⟨y,ny,dy⟩ := VariableOrbitProjectNegative.lift (W:=W) c orb
    (show norm (classMap q σ sd)⁻¹ 2 (x^2)=1 by rw [map_pow,neg,one_pow]) (map_one _)
    (w.trans (repr.trans (mul_one _).symm))
  obtain ⟨z,nz,dz⟩ := VariableOrbitProjectNegative.power c.comm (orb x) neg
  obtain ⟨m,hm⟩ := ho.out
  refine ⟨z/y^m,by rw [_root_.map_div,map_pow,nz,ny,one_pow,div_one],?_⟩
  rw [_root_.map_div,map_pow,dz,dy,congrArg (fun n : ℕ => x^n) hm,pow_succ',pow_mul,mul_div_cancel_right]

#print axioms cyclic
#print axioms divide

end
end Proofs.Beal.VariableOrbitRankPositiveKernel
