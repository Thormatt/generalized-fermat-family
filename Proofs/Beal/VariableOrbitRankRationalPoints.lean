module

public import Proofs.Beal.VariableOrbitProjectDiagonal
public import Proofs.Beal.VariableOrbitRankRational
import Mathlib.Tactic

/-! # Global points at the four conjugate rational phases

Changing the pth root preserves the scaled curve, the negative sign and
the tame fixed condition. The same construction works for every
nonzero phase. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRationalPoints
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

open NumberField VariableCover VariableLocalization
open VariableOrbitRankRational (indices labels)
open VariableOrbitRayOrbitSum (phase)
open VariableOrbitProjectIntegralPoint (normalized)
open VariableOrbitProjectTwistGlobal (fixed square semiconj)
open VariableAwayFields (Range z z_primitive xi_primitive)
open VariableOrbitRayTame (gal)

theorem nonzero {p : ℕ} (big : 32<p) (j : Fin 4) : labels p j ≠ 0 := by
  have h := (show ∀ i, 0 < indices i ∧ indices i ≤ 7 by decide) j
  exact (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt h.1 (by omega))

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]

include p q in
theorem commute (f s : E →+* E) : Function.Commute f s := by
  let r := IsCyclotomicExtension.zeta (p*q) ℚ E
  have hr : IsPrimitiveRoot r (p*q) := IsCyclotomicExtension.zeta_spec (p*q) ℚ E
  obtain ⟨a,_,ha⟩ := hr.eq_pow_of_pow_eq_one (show (f r)^(p*q)=1 by
    rw [←map_pow,hr.pow_eq_one,map_one])
  obtain ⟨b,_,hb⟩ := hr.eq_pow_of_pow_eq_one (show (s r)^(p*q)=1 by
    rw [←map_pow,hr.pow_eq_one,map_one])
  have e : (f.comp s).toRatAlgHom=(s.comp f).toRatAlgHom := by
    apply (hr.powerBasis ℚ).algHom_ext
    rw [hr.powerBasis_gen ℚ]
    change f (s r) = s (f r)
    rw [←hb,←ha,map_pow,map_pow,←ha,←hb,pow_right_comm]
  exact fun x => DFunLike.congr_fun e x

variable (h : Range p q) {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {β : E} {n : ℕ} (scale : 2*β=(p:E)^n) [IsDedekindDomain (Cover q (β^2))]
local notation "θ" => RingEquiv.toRingHom (VariableAwayFields.j E h)
local notation "σ" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "j₀" => classMap q θ (square scale θ)
local notation "s₀" => classMap q σ (square scale σ)

def Point (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q) (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {β : E} {n : ℕ} (scale : 2*β=(p:E)^n) [IsDedekindDomain (Cover q (β^2))]
    (N S : ℤ) (i : ZMod p) : Prop :=
  ∃ (X : E) (pt : X^q=(β*normalized E (phase (z E h) i) N S)^2-β^2),
    let P := pointIdealClass X (β*normalized E (phase (z E h) i) N S) pt
    classMap q (VariableAwayFields.j E h).toRingHom (square scale _) P=P⁻¹ ∧
    classMap q (gal h E gen).toRingEquiv.toRingHom (square scale _) P=P

theorem conjugate {N S : ℤ} {X : E}
    (pt : X^q=(β*normalized E (z E h) N S)^2-β^2)
    (neg : j₀ (pointIdealClass _ _ pt)=(pointIdealClass _ _ pt)⁻¹)
    (tame : s₀ (pointIdealClass _ _ pt)=pointIdealClass _ _ pt)
    {i : ZMod p} (hi : i≠0) : Point E h gen scale N S i := by
  have hz := z_primitive E h
  have hx := xi_primitive E h
  have rt := VariableOrbitRayOrbitSum.primitive hz hi
  let f := VariableAwayFields.mapPair E h hz hx rt hx
  have move : f (z E h)=phase (z E h) i := VariableAwayFields.mapPair_p E h hz hx rt hx
  have y : f (β*normalized E (z E h) N S)=β*normalized E (phase (z E h) i) N S := by
    rw [map_mul,fixed scale,normalized,normalized,map_mul,map_div₀,map_div₀,map_sub,map_add,
      map_one,map_intCast,map_intCast,move]
  have e : (f X)^q=(β*normalized E (phase (z E h) i) N S)^2-β^2 := by
    rw [←map_pow,pt,map_sub,map_pow,y,square scale]
  refine ⟨f X,e,?_⟩
  dsimp only
  rw [←point_class_map q f (square scale f) _ _ pt _ _ e rfl y]
  have cj := semiconj (q:=q) (square scale f) (square scale θ) (square scale θ)
    (commute (p:=p) (q:=q) E f θ)
  have cs := semiconj (q:=q) (square scale f) (square scale σ) (square scale σ)
    (commute (p:=p) (q:=q) E f σ)
  rw [←cj _,←cs _,neg,tame,map_inv]
  exact ⟨rfl,rfl⟩

open VariableRealFactor (O quadratic delta)
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (hv : IsPrimitiveRoot v p)

theorem setup {a b u : ℤ} {e k : ℕ} {y : O B}
    (odd : Odd q) (ab : IsCoprime a b) (sum : a+b=(p:ℤ)^e*u^q)
    (ns : ¬(q:ℤ) ∣ a+b) (shape : 2*β=(p:E)^(e+k)) (ne : β≠0)
    (factor : (p:O B)^(2*k)*quadratic hv a b=(4-delta hv)*y^q)
    {i : ZMod p} (hi : i≠0) : Point E h gen shape (a-b) (a+b) i := by
  obtain ⟨pt,neg,tame⟩ :=
    VariableOrbitProjectDiagonal.setup E h hv gen odd ab sum ns shape ne factor
  exact conjugate E h gen shape pt neg tame hi

#print axioms nonzero
#print axioms commute
#print axioms conjugate
#print axioms setup

end
end Proofs.Beal.VariableOrbitRankRationalPoints
