module

public import Proofs.Beal.VariableOrbitProjectDescent
public import Proofs.Beal.VariableSplitLambdaCover
public import Proofs.Beal.VariableSplitCoverAction
public import Proofs.Beal.VariableSplitTameWeight
import Mathlib.Tactic

/-! # Cyclic projection and the signed endpoint on the split affine cover -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectCover
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableCover VariableLocalization
open VariableSplitThirdChain (D)
open VariableSplitStable (generator)
open VariableSplitFactor (at_branch)
open VariableOrbitProjectKernel (Cyclic norm)

variable {k : Type*} [Field k] {q : ℕ} [Fact q.Prime] {d : k}
  [IsDedekindDomain (Cover q d)]
local notation "J" => ClassGroup (Cover q d)

theorem identity (P : J) : classMap q (RingHom.id k) (show (RingHom.id k) d=d from rfl) P=P := by
  have h : coverMap q (RingHom.id k) (show (RingHom.id k) d=d from rfl)=RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro p
      change coverMap q (RingHom.id k) (show (RingHom.id k) d=d from rfl) (algebraMap k[X] _ p) = algebraMap k[X] _ p
      rw [map_base,Polynomial.map_id]
    exact map_x ..
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective P
  rw [classMap,ClassGroup.map_mk0]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change Ideal.map _ (I:Ideal (Cover q d)) = _
  rw [h,Ideal.map_id]

variable (φ : k →+* k) (hd : φ d=d)
local notation "F" => classMap q φ hd

theorem periodic {a : ℕ} (per : ∀ x, φ^[a] x=x) (P : J) : F^[a] P=P := by
  suffices aux : ∀ (i : ℕ) (s : k →+* k) (sd : s d=d),
      (∀ x, s x=φ^[i] x) → F^[i] P=classMap q s sd P by
    exact (aux a (RingHom.id k) rfl (fun x => (per x).symm)).trans (identity P)
  intro i
  induction i with
  | zero =>
    intro s sd eq
    obtain rfl : s=RingHom.id k := RingHom.ext eq
    exact (identity P).symm
  | succ i ih =>
    intro s sd eq
    let t : k →+* k :=
      { toFun := φ^[i]
        map_zero' := Function.iterate_fixed (map_zero φ) i
        map_one' := Function.iterate_fixed (map_one φ) i
        map_add' := Function.Semiconj₂.iterate (map_add φ) i
        map_mul' := Function.Semiconj₂.iterate (map_mul φ) i }
    have td : t d=d := Function.iterate_fixed hd i
    have es : s=φ.comp t := RingHom.ext fun x => (eq x).trans (Function.iterate_succ_apply' ..)
    subst s
    rw [Function.iterate_succ_apply',ih t td (fun _ => rfl),VariableSplitCoverAction.class_comp]

variable [CharZero k] [Fact (Odd q)] {β : k} (hb : β^2=d) (ne : β≠0)
  (r : k) (hr : IsPrimitiveRoot r q) (fix : φ β=β) (rot : φ r=r)
local notation "ρ" => rotateClass (d:=d) r hr.pow_eq_one
local notation "signedχ" => VariableSplitSigned.signedCharacter q hb ne

include hb ne fix rot

theorem cyclic {a : ℕ} (cop : q.Coprime a) (per : ∀ x, φ^[a] x=x) : Cyclic q a ρ F := by
  refine ⟨cop,periodic φ hd per,fun P => (rotate_commutes q φ hd r hr.pow_eq_one r
    hr.pow_eq_one rot P).symm,?_⟩
  intro P hp
  obtain ⟨n,rfl⟩ := VariableSplitTorsion.fixed_power r hr hb ne P hp
  have gen : F (generator q β hb)=generator q β hb :=
    point_class_map q φ hd 0 β (at_branch q hb) 0 β (at_branch q hb) (map_zero φ) fix
  refine ⟨?_,by rw [map_zpow,gen]⟩
  exact (map_zpow (powMonoidHom q) (generator q β hb) n).trans
    (by change (generator q β hb ^ q)^n=1;rw [VariableSplitTorsion.killed r hr hb,one_zpow])

theorem endpoint {a m : ℕ} (cop : q.Coprime a) (per : ∀ x, φ^[a] x=x)
    {P R A : J} (root : A^(q^m:ℕ)=P/R) (two : R^2=1) (digit : signedχ (D F (A^2)) ≠ 1) :
    ∃ y : J, (D ρ)^[(q-1)*m] y = D F (P^2) ∧ norm F a y=1 ∧ signedχ y ≠ 1 :=
  VariableOrbitProjectEndpoint.endpoint (H:=PowerClasses q k) (χ:=VariableSplitSigned.signedCharacter q hb ne)
    (cyclic φ hd hb ne r hr fix rot cop per) (VariableSplitLambdaCover.class_norm d r hr)
    (VariableSplitTorsion.invariant r hr hb ne) root two digit

#print axioms periodic
#print axioms cyclic
#print axioms endpoint

end
end Proofs.Beal.VariableOrbitProjectCover
