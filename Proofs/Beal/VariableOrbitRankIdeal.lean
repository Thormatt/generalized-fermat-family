module

public import Proofs.Beal.VariableOrbitProjectZero
public import Proofs.Beal.VariableOrbitRayEvenClass
import Mathlib.Tactic

/-! # A qth root ideal for every virtual power class

One may choose any admissible pair of representatives of the element
and the ideal. Their ratio still satisfies the same equality. This avoids
having to coordinate the choices across a family of virtual classes.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankIdeal
noncomputable section
set_option maxHeartbeats 1500000

open NumberField FractionalIdeal VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableClassAction (action)
open VariableOrbitProjectZero (Virtual)
open VariableQuotient (FI principal_count ideal_root)
open scoped nonZeroDivisors

variable {E : Type*} [Field E] [NumberField E] {q : ℕ}
local notation "Cl" => ClassGroup (𝓞 E)

def Represents (c : PowerClasses q E) (C : Cl) : Prop :=
  ∃ (x : Eˣ) (I : (FI E)ˣ), powerClass q x = c ∧ ClassGroup.mk E I = C ∧
    (I:FI E)^q = spanSingleton (𝓞 E)⁰ (x:E)

variable {a b : PowerClasses q E} {C D : ClassGroup (𝓞 E)}

theorem Represents.div (r : Represents a C) (s : Represents b D) :
    Represents (a/b) (C/D) := by
  obtain ⟨x,I,rfl,rfl,eq⟩ := r
  obtain ⟨y,J,rfl,rfl,ey⟩ := s
  refine ⟨x/y,I/J,_root_.map_div (powerClass q) x y,_root_.map_div (ClassGroup.mk E) I J,?_⟩
  rw [Units.val_div_eq_div_val,Units.val_div_eq_div_val,div_pow,eq,ey,map_div₀]

theorem Represents.killed (r : Represents a C) : C^q = 1 := by
  obtain ⟨x,I,_,rfl,eq⟩ := r
  exact VariableOrbitRayEvenIdeal.killed eq

theorem Represents.unit [NeZero q] (r : Represents a C) (one : C = 1) :
    ∃ u : (𝓞 E)ˣ, a = powerClass q (VariableDetection.asUnit E u) := by
  obtain ⟨x,I,rfl,rfl,eq⟩ := r
  obtain ⟨u,z,hz⟩ := VariableOrbitRayEvenIdeal.principal eq one
  refine ⟨u,div_eq_one.mp ?_⟩
  rw [← _root_.map_div (powerClass q) x (VariableDetection.asUnit E u)]
  apply (VariableDetection.trivial_iff q _).mpr
  refine ⟨z,?_⟩
  rw [Units.val_div_eq_div_val,hz]
  exact mul_div_cancel_left₀ _ ((VariableDetection.asUnit E u).ne_zero)

variable [nq : NeZero q]

theorem realize (virt : Virtual q a) : ∃ C : Cl, Represents a C := by
  obtain ⟨x,rfl,orders⟩ := virt
  have nx := spanSingleton_ne_zero_iff (S:=(𝓞 E)⁰) |>.mpr x.ne_zero
  obtain ⟨I,eq,_⟩ := ideal_root nq.out nx (fun P => by
    rw [principal_count P x.ne_zero]
    exact dvd_neg.mpr (orders P))
  have nz : I ≠ 0 := by
    rintro rfl
    rw [zero_pow nq.out] at eq
    exact nx eq.symm
  exact ⟨_,x,Units.mk0 I nz,rfl,rfl,eq⟩

theorem Represents.eigen (r : Represents a C) (J : E ≃+* E) {d : ℕ}
    (eig : powerMap q J.toRingHom a = a^d) : action E J C = C^d := by
  obtain ⟨x,I,rfl,rfl,eq⟩ := r
  exact VariableOrbitRayEvenClass.eigen J eq eig

theorem Represents.fixed (r : Represents a C) (J : E ≃+* E)
    (e : powerMap q J.toRingHom a = a) : action E J C = C :=
  (r.eigen J (d:=1) (by rw [pow_one,e])).trans (pow_one C)

private theorem inv {G : Type*} [Group G] {x : G} (hx : x^q=1) : x^(q-1) = x⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_succ,Nat.sub_add_cancel (NeZero.pos q),hx]

theorem Represents.negative (r : Represents a C) (J : E ≃+* E)
    (e : powerMap q J.toRingHom a = a⁻¹) : action E J C = C⁻¹ := by
  exact (r.eigen J (d:=q-1) (by rw [inv (VariableKernel.classes_exponent a),e])).trans
    (inv r.killed)

#print axioms realize
#print axioms Represents.div
#print axioms Represents.unit
#print axioms Represents.killed
#print axioms Represents.fixed
#print axioms Represents.negative

end
end Proofs.Beal.VariableOrbitRankIdeal
