module

public import Proofs.Beal.VariableOrbitMotionDescent
public import Mathlib.FieldTheory.KummerExtension
import Mathlib.Tactic

/-! # Extend sign and place maps over a prime radical -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionSign
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableDetection (trivial_iff)
open Polynomial

variable {q : ℕ} [Fact q.Prime] {E L K : Type*} [Field E] [Field L] [Field K]
    (j : E →+* E) (v : Eˣ)

abbrev rad (q : ℕ) (v : Eˣ) : E[X] := X^q-C (v:E)

theorem irred (live : powerClass q v≠1) : Irreducible (rad q v) := by
  apply irreducible_X_pow_sub_C_of_prime Fact.out
  exact fun y h => live ((trivial_iff q v).mpr ⟨y,h.symm⟩)

omit [Fact q.Prime] in
theorem lift (f : E →+* K) (a : K) (eq : a^q=f (v:E)) :
    ∃ u : AdjoinRoot (rad q v) →+* K, (∀ b, u (algebraMap E _ b)=f b) ∧
      u (AdjoinRoot.root (rad q v))=a := by
  have h : eval₂ f a (rad q v)=0 := by simp [rad,eq]
  exact ⟨AdjoinRoot.lift f a h,fun _ => AdjoinRoot.lift_of h,AdjoinRoot.lift_root h⟩

theorem place (f : E →+* K) (kill : powerMap q f (powerClass q v)=1) :
    ∃ u : AdjoinRoot (rad q v) →+* K, ∀ b, u (algebraMap E _ b)=f b := by
  obtain ⟨y,hy⟩ := (VariableOrbitMotionDescent.test v f).mp kill
  obtain ⟨u,h,_⟩ := lift v f y hy.symm
  exact ⟨u,h⟩

theorem signRoot [Algebra E L] (sign : powerMap q j (powerClass q v)=(powerClass q v)⁻¹)
    {x : L} (hx : x^q=algebraMap E L (v:E)) :
    ∃ z : L, z^q=algebraMap E L (j (v:E)) := by
  let w := Units.map j.toMonoidHom v * v
  have pos : powerClass q w=1 := by
    unfold w
    rw [map_mul]
    change powerMap q j (powerClass q v) * powerClass q v=1
    rw [sign,inv_mul_cancel]
  obtain ⟨y,hy⟩ := (trivial_iff q w).mp pos
  change j (v:E)*(v:E)=y^q at hy
  refine ⟨algebraMap E L y/x,?_⟩
  rw [div_pow,←map_pow,←hy,map_mul,hx,mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).mpr v.ne_zero)]

#print axioms irred
#print axioms place
#print axioms signRoot

end
end Proofs.Beal.VariableOrbitMotionSign
