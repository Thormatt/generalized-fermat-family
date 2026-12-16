module

public import Proofs.Beal.VariableOrbitRankRationalNorm
import Mathlib.Tactic

/-! # Rotation on intersections of norm kernels

A negative preimage under the rotation difference automatically
belongs to the second kernel if its image does. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRationalRestrict
noncomputable section

open VariableOrbitProjectKernel (Cyclic norm compatible commute)
open VariableOrbitRankRationalNorm (J L)
open VariableSplitThirdChain (D)
variable {A : Type*} [CommGroup A] {q l : ℕ} {j φ ρ : A →* A}

theorem preserves (cm : Function.Commute ρ φ) (l : ℕ) :
    ∀ x ∈ L φ l, ρ x ∈ L φ l := by
  intro x hx
  change norm φ l x=1 at hx
  change norm φ l (ρ x)=1
  rw [←compatible cm l x,hx,map_one]

theorem both (cj : Function.Commute ρ j) (cf : Function.Commute ρ φ) (l : ℕ) :
    ∀ x ∈ J j φ l, ρ x ∈ J j φ l :=
  fun x hx => ⟨preserves cj 2 x hx.1,preserves cf l x hx.2⟩

theorem recover (cy : Cyclic q 2 ρ j) (jf : Function.Commute j φ)
    (rf : Function.Commute ρ φ) (l : ℕ) {y : A}
    (neg : norm j 2 y=1) (hx : norm φ l (D ρ y)=1) : norm φ l y=1 := by
  apply cy.simple
  · have cm := compatible (compatible jf l).symm 2
    rw [←cm y,neg,map_one]
  rw [compatible (commute rf) l y]
  exact hx

variable (H : Subgroup A) (r : A →* A) (st : ∀ x ∈ H, r x ∈ H)

def restrict : H →* H where
  toFun x := ⟨r x,st x x.property⟩
  map_one' := Subtype.ext (map_one r)
  map_mul' x y := Subtype.ext (map_mul r x.val y.val)

theorem iterate (x : H) (n : ℕ) : ((restrict H r st)^[n] x).val = r^[n] x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg r ih

theorem orbit (all : ∀ x, ∏ i ∈ Finset.range q, r^[i] x=1) (x : H) :
    ∏ i ∈ Finset.range q, (restrict H r st)^[i] x=1 := by
  apply Subtype.ext
  change H.subtype (∏ i ∈ Finset.range q, (restrict H r st)^[i] x)=1
  rw [map_prod,←all x.val]
  exact Finset.prod_congr rfl fun i _ => iterate H r st x i

theorem injective (c : Cyclic q l r φ) (le : H ≤ L φ l) :
    Function.Injective (D (restrict H r st)) := by
  intro x y e
  exact Subtype.ext (c.injective (le x.property) (le y.property) (congrArg Subtype.val e))

abbrev Reduced (q : ℕ) (B : Type*) [CommGroup B] :=
  B ⧸ (powMonoidHom q : B →* B).range

def red (q : ℕ) (B : Type*) [CommGroup B] : B →* Reduced q B := QuotientGroup.mk' _

theorem kill (q : ℕ) (x : A) : red q A x ^ q=1 := by
  rw [←map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩

theorem divide (x : A) (h : red q A x=1) : ∃ z, x=z^q := by
  have mem : x ∈ (powMonoidHom q : A →* A).range := (QuotientGroup.eq_one_iff x).mp h
  obtain ⟨z,e⟩ := mem
  exact ⟨z,e.symm⟩

#print axioms recover
#print axioms orbit
#print axioms injective
#print axioms kill
#print axioms divide

end
end Proofs.Beal.VariableOrbitRankRationalRestrict
