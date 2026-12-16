module

public import Proofs.Beal.VariableSplitThirdChain
import Mathlib.Tactic

/-! # Local division from a last nonzero torsion character

A single witness W with D^[k] W=T and χ W of order q suffices. The
rotation-fixed generator T may have zero character. The case k=0
corresponds to a nonzero shift. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBadShift
open VariableSplitThirdChain
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {G C : Type*} [CommGroup G] [CommGroup C]

structure Top (q k : ℕ) (d : G →* G) (χ : G →* C) (T W : G) : Prop where
  fixed : d T = 1
  generate : ∀ x, d x = 1 → ∃ a : ℤ, x=T^a
  kill : T^q = 1
  trivial : ∀ x, χ (d x) = 1
  lift : d^[k] W = T
  order : orderOf (χ W) = q

variable {q k : ℕ} {d : G →* G} {χ : G →* C} {T W : G}

theorem iterate_div (d : G →* G) (n : ℕ) (x y : G) :
    d^[n] (x/y)=d^[n] x / d^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,map_div,Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem iterate_zpow (d : G →* G) (n : ℕ) (x : G) (a : ℤ) :
    d^[n] (x^a)=(d^[n] x)^a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,map_zpow,Function.iterate_succ_apply']

namespace Top
variable (h : Top q k d χ T W)
include h

/-- Every class killed at or below the penultimate level has a preimage. -/
theorem lower {j : ℕ} (le : j ≤ k) (x : G) (hx : d^[j] x=1) : ∃ y, x=d y := by
  induction j generalizing x with
  | zero =>
    exact ⟨1,hx.trans (map_one d).symm⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at hx
    obtain ⟨a,e⟩ := h.generate _ hx
    let z := d^[k-(j+1)] (W^a)
    have ez : d^[j] (d z) = T^a := by
      dsimp only [z]
      rw [←Function.iterate_succ_apply,←Function.iterate_add_apply,
        Nat.add_sub_cancel' le,iterate_zpow,h.lift]
    obtain ⟨y,hy⟩ := ih (by omega) (x / d z) (by rw [iterate_div,e,ez,div_self'])
    exact ⟨y*z,by rw [map_mul,←hy,div_mul_cancel]⟩

theorem equal {x y : G} (e : d^[k] x=d^[k] y) : χ x=χ y := by
  obtain ⟨z,hz⟩ := h.lower le_rfl (x/y) (by rw [iterate_div,e,div_self'])
  apply div_eq_one.mp
  rw [←map_div,hz,h.trivial]

theorem layer {x : G} (hx : d^[k+1] x=1) :
    ∃ a : ℤ, d^[k] x=T^a ∧ χ x=(χ W)^a := by
  rw [Function.iterate_succ_apply'] at hx
  obtain ⟨a,ha⟩ := h.generate _ hx
  exact ⟨a,ha,by rw [←map_zpow]; exact h.equal (by rw [ha,iterate_zpow,h.lift])⟩

theorem drop {x : G} (hx : d^[k+1] x=1) (zero : χ x=1) : d^[k] x=1 := by
  obtain ⟨a,e,v⟩ := h.layer hx
  have p := v.symm.trans zero
  rw [←orderOf_dvd_iff_zpow_eq_one,h.order] at p
  obtain ⟨b,hb⟩ := p
  rw [e,hb,zpow_mul,zpow_natCast,h.kill,one_zpow]

/-- No upper bound on the original length of a torsion witness is needed. -/
theorem primary {j : ℕ} {x : G} (hx : d^[j] x=1) : d^[k+1] x=1 := by
  induction j generalizing x with
  | zero =>
    change x=1 at hx
    rw [hx]
    exact Function.iterate_fixed (map_one d) _
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact h.drop (ih hx) (h.trivial x)

theorem value {j : ℕ} {x : G} (hx : d^[j] x=1) : ∃ a : ℤ, χ x=(χ W)^a := by
  obtain ⟨a,_,e⟩ := h.layer (h.primary hx)
  exact ⟨a,e⟩

theorem killed {x : G} {i : ℕ} (pos : 0 < i) : χ (d^[i] x) = 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Function.iterate_succ_apply',h.trivial]

theorem interior {x z : G} {j i : ℕ} (pos : 0 < i) (hx : d^[j] (x/d^[i] z)=1) :
    ∃ a : ℤ, χ x=(χ W)^a := by
  obtain ⟨a,e⟩ := h.value hx
  rw [map_div,h.killed pos,div_one] at e
  exact ⟨a,e⟩

theorem single {x z : G} {j i : ℕ} (pos : 0 < i) (hx : d^[j] (x/d^[i] z)=1)
    (zero : χ x=1) : ∃ y, x=d y := by
  have v : χ (x/d^[i] z)=1 := by rw [map_div,zero,h.killed pos,div_one]
  obtain ⟨y,e⟩ := h.lower le_rfl _ (h.drop (h.primary hx) v)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Function.iterate_succ_apply'] at e
  exact ⟨y*d^[n] z,by rw [map_mul,←e,div_mul_cancel]⟩

end Top

#print axioms Top.primary
#print axioms Top.interior
#print axioms Top.single

end
end Proofs.Beal.VariableOrbitBadShift
