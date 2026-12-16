module

public import Proofs.Beal.VariableOrbitShiftSeparate
public import Proofs.Beal.VariableAwayAssembly
import Mathlib.Tactic

/-! # The shifted abscissa and its conjugate are distinct -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftDistinct
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableOrbitProjectAxisNormalize
open VariableAwayFields (Range j)
open VariableAwayAssembly (embed)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {B : Type*} [Field B] [CharZero B] {v y : B} {a b : ℤ}

omit [CharZero B] in
private theorem nz (hv : IsPrimitiveRoot v p) : 2-(v+v⁻¹)≠0 := by
  intro bad
  apply hv.ne_one hp.out.one_lt
  have vz := hv.ne_zero hp.out.ne_zero
  have e : (v-1)^2=0 := by
    have eq : (v-1)^2 = -v*(2-(v+v⁻¹)) := by field_simp; ring
    rw [eq,bad,mul_zero]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)

theorem moved (hv : IsPrimitiveRoot v p) (op : 2<p)
    (cop : IsCoprime a b) (depth : (q:ℤ)^2 ∣ b) (bn : b≠0)
    (h : ZMod p) (h0 : h≠0)
    (eq : y^q=1-(2-(v+v⁻¹))*t a b v h*(1-t a b v h))
    {L : Type*} [Field L] (f : B →+* L) (σ : L ≃+* L) (inv : σ (f v)=(f v)⁻¹) :
    σ (f ((2-(v+v⁻¹))*y)) ≠ f ((2-(v+v⁻¹))*y) := by
  let D := 2-(v+v⁻¹)
  have dz : f D ≠ 0 := (map_ne_zero f).mpr (nz hv)
  have fix : σ (f D)=f D := by
    simp only [D,map_sub,map_ofNat,map_add,map_inv₀,inv,inv_inv,add_comm (f v)⁻¹]
  have mirror : σ (f (t a b v h)) = f (t a b v (-h)) := by
    simp only [t,map_div₀,map_add,map_mul,map_intCast,map_pow,phase_neg hv,inv,inv_pow,
      map_inv₀]
  intro same
  change σ (f (D*y))=f (D*y) at same
  rw [map_mul,map_mul,fix] at same
  have sy := mul_left_cancel₀ dz same
  have e : (f y)^q=1-f D*(f (t a b v h)*(1-f (t a b v h))) := by
    rw [←map_pow,eq]
    simp only [D,map_sub,map_one,map_mul,mul_assoc]
  have e' := congrArg σ e
  rw [map_pow σ,sy,e] at e'
  simp only [map_sub σ,map_one σ,map_mul σ,fix,mirror] at e'
  have g := mul_left_cancel₀ dz (sub_right_inj.mp e')
  apply VariableOrbitShiftSeparate.separate hv op cop depth bn h h0
  apply f.injective
  simpa only [map_mul,map_sub,map_one] using g

section
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (range : Range p q)
    [NumberField B] [IsCyclotomicExtension {p} ℚ B]

theorem distinct (hv : IsPrimitiveRoot v p)
    (cop : IsCoprime a b) (depth : (q:ℤ)^2 ∣ b) (bn : b≠0)
    (h : ZMod p) (h0 : h≠0)
    (eq : y^q=1-(2-(v+v⁻¹))*t a b v h*(1-t a b v h)) :
    j E range (embed E range hv ((2-(v+v⁻¹))*y)) ≠ embed E range hv ((2-(v+v⁻¹))*y) :=
  moved hv range.odd cop depth bn h h0 eq (embed E range hv) (j E range)
    (VariableAwayFields.embed_conj E range hv (VariableAwayAssembly.root E range))

end

#print axioms moved
#print axioms distinct

end
end Proofs.Beal.VariableOrbitShiftDistinct
