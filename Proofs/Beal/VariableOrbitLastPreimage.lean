module

public import Proofs.Beal.VariableOrbitLinePreimage
import Mathlib.Tactic

/-! # Signed affine constraints at the first tame weight

Use the translated torsion line exactly when the next division
reaches the endpoint. The chosen embedding determines the sign of
the translation. Earlier divisions keep only invariant torsion lines. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLastPreimage
open VariableCover VariableLocalization VariableSplitThirdChain VariableSplitStable
open VariableOrbitAffineEnd
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {L K F : Type*} [Field L] [Field K] [Field F]

def Restrict (q : ℕ) (b : K) (c : L) (t a : PowerClasses q K) (f : L →+* K)
    (x : PowerClasses q L) : Prop :=
  (f c=b ∧ ∃ j : ℤ, powerMap q f x=a*t^j) ∨
  (f c= -b ∧ ∃ j : ℤ, powerMap q f x=a⁻¹*t^j)

def offset {C : Type*} [CommGroup C] (m : ℕ) (last : Bool) (a : C) : C :=
  if last then a^((-1:ℤ)^m) else 1

def active {C : Type*} [CommGroup C] (q g k : ℕ) (last : Bool) (t : C) : C :=
  if last=true ∨ (g:ZMod q)^k=1 then t else 1

private theorem positive {C : Type*} [CommGroup C] {t a y : C}
    (h : On t (y/a)) : ∃ j : ℤ, y=a*t^j := by
  obtain ⟨j,e⟩ := h
  exact ⟨j,by rw [←e,mul_div_cancel]⟩

private theorem negative {C : Type*} [CommGroup C] {t a y : C}
    (h : On t (y/a)) : ∃ j : ℤ, y⁻¹=a⁻¹*t^j := by
  obtain ⟨j,e⟩ := positive h
  exact ⟨-j,by rw [e,mul_inv,zpow_neg]⟩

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

def Ready (t a : PowerClasses q K) (Q : ClassGroup (Cover q d)) : Prop :=
  ∀ Y : G, loc Q=D ρ Y → On t (χ Y / a)

section Weight
variable [Fact (Irreducible (branchPoly d))]
    {g k n m : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (s : F →+* F) (sd : s d=d) (sr : s r=r^g)
    (u : K →+* K) (ub : u b=b) (compat : ∀ x, i (s x)=u (i x))
    (W : ClassGroup (Cover q e))
    (lift : (D (rotateClass (d:=e) (i r) (hr.map_of_injective i.injective).pow_eq_one))^[k] W =
      generator q b hb)
    (nz : VariableSplitSigned.signedCharacter q hb ne W≠1)
local notation "R" => D (rotateClass (d:=d) r hr.pow_eq_one)

include gen sr ub compat lift nz in
theorem ready (Q : ClassGroup (Cover q d)) (A : G) (last : Bool)
    (depth : q-1 ∣ 1+n) (atDepth : if last then n+1=(q-1)*m else n+2 ≤ (q-1)*m)
    (fixed : classMap q s sd (R^[n] Q)=R^[n] Q)
    (root : loc (R^[n] Q)=A^(q^m:ℕ)) :
    Ready r hr i fe hb ne (active q g k last (χ W)) (offset m last (χ A)) Q := by
  intro Y pre
  have rel := root
  rw [VariableSplitTameDouble.transport (i r) rl i fe hr rfl,pre,
    ←Function.iterate_succ_apply] at rel
  cases last with
  | true =>
    change n.succ=(q-1)*m at atDepth
    rw [atDepth] at rel
    rw [active,ite_eq_left (.inl rfl)]
    exact endpoint (i r) rl hb ne W lift nz Y A rel
  | false =>
    change n+2 ≤ (q-1)*m at atDepth
    rw [show offset m false (χ A)=1 from rfl,div_one,active]
    split
    · exact before (i r) rl hb ne W lift nz Y A (by omega) rel
    · rename_i off
      have kpos : 0 < k := Nat.pos_of_ne_zero (by
        intro eq
        exact off (.inr (by rw [eq,pow_zero])))
      have impossible : ¬(0 < k ∧ (g:ZMod q)^(1+k)=g) := by
        rintro ⟨_,e⟩
        rw [pow_add,pow_one] at e
        have p : q.Prime := Fact.out
        exact off (.inr ((gen.isUnit (by have := p.two_le; omega)).mul_left_cancel
          (e.trans (mul_one _).symm)))
      have h := VariableOrbitLinePreimage.ready r hr i fe hb ne gen s sd sr u ub compat
        W lift nz Q A depth atDepth fixed root Y pre
      rw [ite_eq_right impossible] at h
      have zero : χ T=1 := by
        rw [←lift]
        exact VariableSplitTameDouble.killed (i r) rl hb ne W kpos
      rw [zero] at h
      exact h
end Weight

section Image
variable [CharZero L] {a c : L} [IsDedekindDomain (Cover q a)]
    (j : F →+* L) (jd : j d=a) (f : L →+* K) (sq : f.comp j=i)
    (hc : c^2=a) (nc : c≠0)

include sq in
theorem image {t z : PowerClasses q K}
    (P : ClassGroup (Cover q d)) (Q : ClassGroup (Cover q a))
    (pre : Q / rotateClass (j r) (hr.map_of_injective j.injective).pow_eq_one Q =
      classMap q j jd P)
    (h : Ready r hr i fe hb ne t z P) :
    Restrict q b c t z f (VariableSplitSigned.signedCharacter q hc nc Q) := by
  subst i
  have fa : f a=e := by rw [←jd]; exact fe
  let Y := classMap q f fa Q
  have eq := congrArg (classMap q f fa) pre
  rw [map_div,rotate_commutes q f fa (j r) (hr.map_of_injective j.injective).pow_eq_one
    ((f.comp j) r) (hr.map_of_injective (f.comp j).injective).pow_eq_one rfl,
    VariableSplitCoverAction.class_comp] at eq
  have y := h Y eq.symm
  have sqb : (f c)^2=b^2 := by rw [←map_pow,hc,fa,hb]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqb with pos|neg
  · left
    refine ⟨pos,?_⟩
    rw [←VariableSplitCoverAction.signed_character_map q f fa nc ne pos hc hb]
    exact positive y
  · right
    refine ⟨neg,?_⟩
    rw [←VariableSplitCoverAction.signed_character_map q f fa nc (neg_ne_zero.mpr ne) neg hc
      ((neg_sq b).trans hb),VariableSplitCoverAction.signed_neg q ne hb]
    exact negative y

end Image

#print axioms ready
#print axioms image

end
end Proofs.Beal.VariableOrbitLastPreimage
