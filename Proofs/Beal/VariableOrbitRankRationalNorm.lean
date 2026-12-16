module

public import Proofs.Beal.VariableOrbitProjectKernel
import Mathlib.Tactic

/-! # Signed norm kernels for the rational diagonal

The global group is the tame fixed part of the intersection of two
norm kernels. Each local group only imposes the Frobenius norm condition.
A square removes the two-torsion ambiguity before projecting. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRationalNorm
noncomputable section

open VariableOrbitProjectKernel (norm telescope)
open VariableSplitThirdChain (D D_apply)

variable {A B : Type*} [CommGroup A] [CommGroup B]
    (j φ : A →* A) (l : ℕ) (σ : A →* A)

def J : Subgroup A := (norm j 2).ker ⊓ (norm φ l).ker

def G : Subgroup A := J j φ l ⊓ σ.eqLocus (MonoidHom.id A)

def inc : G j φ l σ →* J j φ l := Subgroup.inclusion inf_le_left

theorem mem (x : A) : x ∈ J j φ l ↔ norm j 2 x=1 ∧ norm φ l x=1 := Iff.rfl

theorem fixed (x : A) : x ∈ G j φ l σ ↔ x ∈ J j φ l ∧ σ x=x := Iff.rfl

theorem full {x : J j φ l} (h : σ x=x.val) : ∃ y : G j φ l σ, x=inc j φ l σ y :=
  ⟨⟨x.val,x.property,h⟩,rfl⟩

variable (ψ : B →* B) (f : A →* B) (cm : Function.Semiconj f φ ψ)

def L (ψ : B →* B) (l : ℕ) : Subgroup B := (norm ψ l).ker

include cm in
theorem norm_map (x : A) : f (norm φ l x)=norm ψ l (f x) := by
  induction l generalizing x with
  | zero => rw [VariableOrbitProjectKernel.zero,VariableOrbitProjectKernel.zero,map_one]
  | succ l ih =>
    rw [VariableOrbitProjectKernel.step,VariableOrbitProjectKernel.step,map_mul,ih]
    exact congrArg (fun t => f x * norm ψ l t) (cm x)

def transport (cm : Function.Semiconj f φ ψ) : J j φ l →* L ψ l where
  toFun x := ⟨f x,by
    change norm ψ l (f x)=1
    rw [←norm_map φ l ψ f cm]
    have e : norm φ l x.val=1 := x.property.2
    rw [e,map_one]⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f _ _)

theorem project {P : A} (per : ∀ x, φ^[l] x=x)
    (neg : norm j 2 (D φ (P^2))=1) (fix : σ (D φ (P^2))=D φ (P^2)) :
    D φ (P^2) ∈ G j φ l σ :=
  ⟨⟨neg,by change norm φ l (D φ (P^2))=1; rw [D_apply,telescope,per,div_self']⟩,fix⟩

theorem local_project (per : ∀ x, ψ^[l] x=x) (U : B) : D ψ (U^2) ∈ L ψ l := by
  change norm ψ l (D ψ (U^2))=1
  rw [D_apply,telescope,per,div_self']

include cm in
theorem lift {n : ℕ} {P : A} {U T : B} (root : U^n=f P/T) (two : T^2=1) :
    f (D φ (P^2)) = D ψ (U^2) ^ n := by
  rw [← map_pow,pow_right_comm U,root,div_pow,two,div_one,D_apply,D_apply,
    map_div,cm (P^2),map_pow]

/-- A lift in the local norm kernel with specified representative. -/
theorem lifted {n : ℕ} {P : A} {U T : B}
    (cm : Function.Semiconj f φ ψ) (per : ∀ x, ψ^[l] x=x)
    (x : G j φ l σ) (ex : x.val=D φ (P^2)) (root : U^n=f P/T) (two : T^2=1) :
    ∃ y : L ψ l, transport j φ l ψ f cm (inc j φ l σ x)=y^n ∧ y.val=D ψ (U^2) := by
  refine ⟨⟨_,local_project l ψ per U⟩,Subtype.ext ?_,rfl⟩
  change f x.val = D ψ (U^2) ^ n
  rw [ex]
  exact lift φ ψ f cm root two

#print axioms norm_map
#print axioms project
#print axioms local_project
#print axioms lifted

end
end Proofs.Beal.VariableOrbitRankRationalNorm
