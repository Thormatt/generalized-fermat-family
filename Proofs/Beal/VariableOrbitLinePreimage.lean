module

public import Proofs.Beal.VariableOrbitAffineEnd
public import Proofs.Beal.VariableSplitTameLine
import Mathlib.Tactic

/-! # Local restrictions on a Kummer preimage at every weight

The lifted class itself supplies the first division locally. Its
character lies on the last torsion line. At positive torsion depth the
next weight forces triviality unless it coincides with this line. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLinePreimage
open VariableCover VariableLocalization VariableSplitThirdChain VariableSplitStable
open VariableOrbitAffineEnd VariableSplitTameLine VariableOrbitBadResonance
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {L K F : Type*} [Field L] [Field K] [Field F]

def Restrict (q g w k : ℕ) (t : PowerClasses q K) (f : L →+* K) (x η : PowerClasses q L) :
    Prop :=
  if 0 < k ∧ (g:ZMod q)^(w+k)=g then ∃ a : ℤ, powerMap q f x=t^a
  else OnLine q f x η

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
    {d : F} [IsDedekindDomain (Cover q d)]
    [CharZero K] {e b : K} [IsDedekindDomain (Cover q e)]
    (r : F) (hr : IsPrimitiveRoot r q) (i : F →+* K) (fe : i d=e)
    (hb : b^2=e) (ne : b≠0)

local notation "G" => ClassGroup (Cover q e)
local notation "loc" => classMap q i fe
local notation "rl" => hr.map_of_injective i.injective
local notation "ρ" => rotateClass (d:=e) (i r) (IsPrimitiveRoot.pow_eq_one rl)
local notation "χ" => VariableSplitSigned.signedCharacter q hb ne
local notation "T" => generator q b hb

/-- This condition refers only to divisions over the chosen split place. -/
def Ready (g w k : ℕ) (t : PowerClasses q K) (Q : ClassGroup (Cover q d)) : Prop :=
  ∀ Y : G, loc Q=D ρ Y →
    if 0 < k ∧ (g:ZMod q)^(w+k)=g then On t (χ Y) else On (χ T) (χ Y)

section Weight
variable [Fact (Irreducible (branchPoly d))]
    {g w k n m : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (s : F →+* F) (sd : s d=d) (sr : s r=r^g)
    (u : K →+* K) (ub : u b=b) (compat : ∀ x, i (s x)=u (i x))
    (W : ClassGroup (Cover q e))
    (lift : (D (rotateClass (d:=e) (i r) (hr.map_of_injective i.injective).pow_eq_one))^[k] W =
      generator q b hb)
    (nz : VariableSplitSigned.signedCharacter q hb ne W≠1)
local notation "R" => D (rotateClass (d:=d) r hr.pow_eq_one)

include gen sr ub compat lift nz in
theorem ready (Q : ClassGroup (Cover q d)) (A : G)
    (depth : q-1 ∣ w+n) (gap : n+2 ≤ (q-1)*m)
    (fixed : classMap q s sd (R^[n] Q)=R^[n] Q)
    (root : loc (R^[n] Q)=A^(q^m:ℕ)) : Ready r hr i fe hb ne g w k (χ W) Q := by
  intro Y pre
  rw [VariableSplitTameDouble.transport (i r) rl i fe hr rfl,pre,
    ←Function.iterate_succ_apply] at root
  have line := before (i r) rl hb ne W lift nz Y A (by omega) root
  split
  · exact line
  · rename_i off
    by_cases pos : 0 < k
    · have ue : u e=e := by rw [←hb,map_pow,ub]
      have ur : u (i r)=(i r)^g := by rw [←compat,sr,map_pow]
      have fix : classMap q u ue T=T :=
        point_class_map q u ue 0 b (VariableSplitFactor.at_branch q hb) 0 b
          (VariableSplitFactor.at_branch q hb) (map_zero u) ub
      have turn (x : ClassGroup (Cover q d)) :
          loc (rotateClass (d:=d) r hr.pow_eq_one x)=ρ (loc x) :=
        rotate_commutes q i fe r hr.pow_eq_one (i r) (IsPrimitiveRoot.pow_eq_one rl) rfl x
      have cm (x : ClassGroup (Cover q d)) :
          loc (classMap q s sd x)=classMap q u ue (loc x) := by
        have e' : i.comp s=u.comp i := RingHom.ext compat
        rw [VariableSplitCoverAction.class_comp,VariableSplitCoverAction.class_comp]
        generalize_proofs
        simp only [e']
      have stable := localized (rotateClass (d:=d) r hr.pow_eq_one) (classMap q s sd)
        (VariableSplitTameWeight.action r hr g s sd sr) (VariableFixed.isogeny_injective d r hr)
        ρ (classMap q u ue) loc turn cm Q fixed
      have zero := vanish ρ (classMap q u ue) (VariableSplitTameWeight.action (i r) rl g u ue ur)
        (VariableOrbitBadDivision.top (i r) rl hb ne W lift nz)
        (VariableSplitTorsion.invariant (i r) rl hb ne) fix pos
        (distinct gen depth (fun e => off ⟨pos,e⟩)) (powerMap q u)
        (VariableSplitCoverAction.signed_character_map q u ue ne ne ub hb hb) stable pre line
      exact ⟨0,by rw [zero,zpow_zero]⟩
    · have eq : k=0 := by omega
      subst k
      change W=T at lift
      rw [←lift]
      exact line
end Weight

section Image
variable [CharZero L] {a c : L} [IsDedekindDomain (Cover q a)]
    (j : F →+* L) (jd : j d=a) (f : L →+* K) (sq : f.comp j=i)
    (hc : c^2=a) (nc : c≠0) (v : Lˣ) (hv : (v:L)=((2*c)⁻¹)^2)

include sq hv in
theorem image {g w k : ℕ} {t : PowerClasses q K}
    (P : ClassGroup (Cover q d)) (Q : ClassGroup (Cover q a))
    (pre : Q / rotateClass (j r) (hr.map_of_injective j.injective).pow_eq_one Q =
      classMap q j jd P)
    (h : Ready r hr i fe hb ne g w k t P) :
    Restrict q g w k t f (VariableSplitSigned.signedCharacter q hc nc Q)
      (QuotientGroup.mk' (powers q L) v) := by
  subst i
  have fa : f a=e := by rw [←jd]; exact fe
  let Y := classMap q f fa Q
  have eq := congrArg (classMap q f fa) pre
  rw [map_div,rotate_commutes q f fa (j r) (hr.map_of_injective j.injective).pow_eq_one
    ((f.comp j) r) (hr.map_of_injective (f.comp j).injective).pow_eq_one rfl,
    VariableSplitCoverAction.class_comp] at eq
  have readyY := h Y eq.symm
  have sqb : (f c)^2=b^2 := by rw [←map_pow,hc,fa,hb]
  have sign : f c=b ∨ f c= -b := sq_eq_sq_iff_eq_or_eq_neg.mp sqb
  have val : (Units.map f.toMonoidHom v : K)=((2*b)⁻¹)^2 := by
    change f (v:L)=_
    rw [hv,map_pow,map_inv₀,map_mul,map_ofNat,inv_pow,mul_pow,sqb,←mul_pow,←inv_pow]
  have branch : χ T=powerMap q f (QuotientGroup.mk' (powers q L) v) :=
    VariableSplitBranchDefect.value hb ne _ val
  have transfer (z : PowerClasses q K) (hz : On z (χ Y)) :
      ∃ a : ℤ, powerMap q f (VariableSplitSigned.signedCharacter q hc nc Q)=z^a := by
    obtain ⟨a,ha⟩ := hz
    rcases sign with pos|neg
    · exact ⟨a,(VariableSplitCoverAction.signed_character_map q f fa nc ne pos hc hb Q).symm.trans ha⟩
    · refine ⟨-a,?_⟩
      rw [←VariableSplitCoverAction.signed_character_map q f fa nc (neg_ne_zero.mpr ne) neg hc
        ((neg_sq b).trans hb),VariableSplitCoverAction.signed_neg q ne hb]
      exact (congrArg Inv.inv ha).trans (zpow_neg z a).symm
  unfold Restrict
  split
  · rename_i hit
    rw [ite_eq_left hit] at readyY
    exact transfer t readyY
  · rename_i off
    rw [ite_eq_right off,branch] at readyY
    exact transfer _ readyY
end Image

#print axioms ready
#print axioms image

end
end Proofs.Beal.VariableOrbitLinePreimage
