module

public import Proofs.Beal.VariableOrbitBadResonance
public import Proofs.Beal.VariableSplitTameWeight
public import Proofs.Beal.VariableSplitTameCompare
public import Proofs.Beal.VariableSplitCoverAction
import Mathlib.Tactic

/-! # Double division at split places of arbitrary torsion length

The only local torsion input is W, a division of the branch generator
with nontrivial character. A length k+1 allows the weight −k before the
endpoint. When k is positive the second division additionally requires
that n+1 and k give distinct tame scalars. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBadDivision
open VariableSplitFactor VariableCover VariableLocalization VariableSplitThirdChain VariableSplitStable
open VariableSplitTorsion VariableSplitTameDouble VariableSplitTameWeight
open VariableOrbitBadShift VariableOrbitBadResonance
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
    {K : Type*} [Field K] [CharZero K] {e b : K} [IsDedekindDomain (Cover q e)]

private theorem untwist {C : Type*} [CommGroup C] (x y : C) (m : ℕ) (a : ℤ)
    (eq : 1 / x^((-1:ℤ)^m) = y^a) : ∃ j : ℤ, x=y^j := by
  refine ⟨a * (-((-1:ℤ)^m)),?_⟩
  rw [zpow_mul,←eq,one_div,zpow_neg,inv_zpow,inv_inv,←zpow_mul,←sq,pow_right_comm]
  simp

private theorem mixed {C : Type*} [CommGroup C] {x y : C} {n : ℕ} (a : ℤ) (e : x^n=y) :
    (x^a)^n=y^a := (map_zpow (powMonoidHom n) x a).trans (congrArg (fun c => c^a) e)

local notation "G" => ClassGroup (Cover q e)

section Local
variable (r : K) (hr : IsPrimitiveRoot r q) (hb : b^2=e) (ne : b≠0)
    {k : ℕ} (W : ClassGroup (Cover q e))
    (lift : (D (rotateClass (d:=e) r hr.pow_eq_one))^[k] W=generator q b hb)
    (nz : VariableSplitSigned.signedCharacter q hb ne W≠1)

local notation "ρ" => rotateClass (d:=e) r hr.pow_eq_one
local notation "λ₀" => D ρ
local notation "χ" => VariableSplitSigned.signedCharacter q hb ne
local notation "T" => generator q b hb

include lift nz

theorem top : VariableOrbitBadShift.Top (C:=PowerClasses q K) q k λ₀ χ T W := by
  refine ⟨?_,?_,VariableSplitTorsion.killed r hr hb,?_,lift,
    orderOf_eq_prime (VariableKernel.classes_exponent _) nz⟩
  · rw [D_apply,rotate_generator e r hr b hb,div_self']
  · exact fun x h => fixed_power r hr hb ne x (div_eq_one.mp h).symm
  · intro x
    rw [D_apply,map_div,invariant r hr hb ne,div_self']

theorem endpoint (P A : G) {m : ℕ} (root : λ₀^[(q-1)*m] P=A^(q^m:ℕ))
    (zero : χ P=1) : ∃ a : ℤ, χ A=(χ W)^a := by
  obtain ⟨X,hx,hχ⟩ := correction r hr hb ne P A le_rfl root
  rw [Nat.sub_self,Function.iterate_zero_apply] at hx
  obtain ⟨a,ha⟩ := (top r hr hb ne W lift nz).value hx
  rw [map_div,zero,hχ] at ha
  exact untwist (χ A) (χ W) m a ha

variable (g : ℕ) (u : K →+* K) (ub : u b=b) (ur : u r=r^g)
include ub ur

theorem inside (P A : G) {n m : ℕ} (lt : n < (q-1)*m) (root : λ₀^[n] P=A^(q^m:ℕ)) :
    powerMap q u (χ P) ^ (g^k:ℕ) = χ P := by
  have ue : u e=e := by rw [←hb,map_pow,ub]
  have fix : classMap q u ue T=T :=
    point_class_map q u ue 0 b (at_branch q hb) 0 b (at_branch q hb) (map_zero u) ub
  have H := top r hr hb ne W lift nz
  have wt := last ρ (classMap q u ue) (action r hr g u ue ur) H (invariant r hr hb ne) fix
  rw [VariableSplitCoverAction.signed_character_map q u ue ne ne ub hb hb] at wt
  obtain ⟨X,hx,_⟩ := correction r hr hb ne P A lt.le root
  obtain ⟨a,ha⟩ := H.interior (by omega) hx
  rw [ha,map_zpow]
  exact mixed (C:=PowerClasses q K) a wt

theorem twice (P A : G) {n m : ℕ} (gap : n+2 ≤ (q-1)*m) (root : λ₀^[n] P=A^(q^m:ℕ))
    (zero : χ P=1)
    (stable : (VariableSplitTameSeries.series ρ g)^[n]
      (classMap q u (show u e=e by rw [←hb,map_pow,ub]) P)=P)
    (diff : 0 < k → (g:ZMod q)^(n+1) ≠ (g:ZMod q)^k) :
    ∃ Y, P=λ₀ (λ₀ Y) := by
  by_cases pos : 0 < k
  · have ue : u e=e := by rw [←hb,map_pow,ub]
    have fix : classMap q u ue T=T :=
      point_class_map q u ue 0 b (at_branch q hb) 0 b (at_branch q hb) (map_zero u) ub
    have H := top r hr hb ne W lift nz
    obtain ⟨X,hx,_⟩ := correction r hr hb ne P A (by omega) root
    obtain ⟨Y,pre⟩ := H.single (by omega) hx zero
    have rel : λ₀^[n+1] Y=A^(q^m:ℕ) := by rw [Function.iterate_succ_apply,←pre,root]
    obtain ⟨X',hx',_⟩ := correction r hr hb ne Y A (by omega) rel
    have van := vanish ρ (classMap q u ue) (action r hr g u ue ur) H
      (invariant r hr hb ne) fix pos (diff pos) (powerMap q u)
      (VariableSplitCoverAction.signed_character_map q u ue ne ne ub hb hb)
      stable pre (H.interior (by omega) hx')
    obtain ⟨Z,hz⟩ := H.single (by omega) hx' van
    exact ⟨Z,by rw [pre,hz]⟩
  · have eq : k=0 := by omega
    subst k
    change W=T at lift
    rw [lift] at nz
    exact VariableSplitTameDouble.twice r hr hb ne nz P A gap root zero

end Local

section Global
variable {F : Type*} [Field F] {d : F} [IsDedekindDomain (Cover q d)]
    [Fact (Irreducible (branchPoly d))]
    (r : F) (hr : IsPrimitiveRoot r q) (g : ℕ) (s : F →+* F) (sd : s d=d) (sr : s r=r^g)
    (i : F →+* K) (fe : i d=e) (hb : b^2=e) (ne : b≠0)
    (u : K →+* K) (ub : u b=b) (compat : ∀ x, i (s x)=u (i x))

local notation "R" => rotateClass (d:=d) r hr.pow_eq_one
local notation "loc" => classMap q i fe
local notation "rl" => hr.map_of_injective i.injective
local notation "ρ" => rotateClass (d:=e) (i r) (IsPrimitiveRoot.pow_eq_one rl)
local notation "χ" => VariableSplitSigned.signedCharacter q hb ne

include sr ub compat in
theorem double {k : ℕ} (W : G) (lift : (D ρ)^[k] W=generator q b hb) (nz : χ W≠1)
    (Q : ClassGroup (Cover q d)) (A : G) {n m : ℕ} (gap : n+2 ≤ (q-1)*m)
    (fixed : classMap q s sd ((D R)^[n] Q)=(D R)^[n] Q)
    (root : loc ((D R)^[n] Q)=A^(q^m:ℕ)) (zero : χ (loc Q)=1)
    (diff : 0 < k → (g:ZMod q)^(n+1) ≠ (g:ZMod q)^k) :
    VariableSplitTameCompare.Twice r hr i fe Q := by
  have ue : u e=e := by rw [←hb,map_pow,ub]
  have ur : u (i r)=(i r)^g := by rw [←compat,sr,map_pow]
  have turn (x : ClassGroup (Cover q d)) : loc (R x)=ρ (loc x) :=
    rotate_commutes q i fe r hr.pow_eq_one (i r) (IsPrimitiveRoot.pow_eq_one rl) rfl x
  have commute (x : ClassGroup (Cover q d)) :
      loc (classMap q s sd x)=classMap q u ue (loc x) := by
    have e' : i.comp s=u.comp i := RingHom.ext compat
    rw [VariableSplitCoverAction.class_comp,VariableSplitCoverAction.class_comp]
    generalize_proofs
    simp only [e']
  rw [VariableSplitTameDouble.transport (i r) rl i fe hr rfl] at root
  exact twice (i r) rl hb ne W lift nz g u ub ur (loc Q) A gap root zero
    (localized R (classMap q s sd) (action r hr g s sd sr)
      (VariableFixed.isogeny_injective d r hr) ρ (classMap q u ue) loc turn commute Q fixed) diff

end Global

#print axioms endpoint
#print axioms inside
#print axioms twice
#print axioms double

end
end Proofs.Beal.VariableOrbitBadDivision
