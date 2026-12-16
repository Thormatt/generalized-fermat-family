module

public import Proofs.Beal.VariableOrbitProjectDisk
public import Proofs.Beal.VariableOrbitProjectCyclotomic
import Mathlib.Tactic

/-! # Lifting the ordinate in one simple residue disk -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectDiskExist
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open MvPolynomial VariableOrbitProjectRoots
open VariableOrbitProjectSource (slope factor slope_eval)

variable {R K : Type*} [CommRing R] [Field K] {π : R} {red : R →+* K}

/-- One-dimensional instance of scaled interpolation, with no chosen
solution needed for the affine residue equation. -/
theorem scalar [IsAdicComplete (Ideal.span {π}) R]
    (surj : Function.Surjective red) (ker : ∀ x, red x = 0 ↔ π ∣ x)
    (F : MvPolynomial Unit R) (a b : K) (ha : a ≠ 0)
    (eq : map red F = C b + C a * X ()) :
    ∃ u : R, eval (fun _ : Unit => u) F = 0 := by
  let A : Unit → Unit → K := fun _ _ => a
  have aff (j : Unit) : map red F = C b + ∑ i, C (A j i) * X i := by
    simpa [A] using eq
  have onto : Function.Surjective (fun u : Unit → K => fun j => ∑ i, A j i * u i) := by
    intro y
    refine ⟨fun i => a⁻¹ * y i,?_⟩
    funext j
    cases j
    simp [A,ha]
  obtain ⟨u,h⟩ := VariableOrbitProjectLift.exists_zero (F:=fun _ : Unit => F)
    (b:=fun _ => b) surj ker aff onto
  exact ⟨u (),h ()⟩

private theorem transform {S : Type*} [CommRing S] (φ : MvPolynomial Unit R →+* S)
    (f : Polynomial R) (Z : MvPolynomial Unit R) :
    φ ((f.map C).eval Z) = (f.map (φ.comp C)).eval (φ Z) := by
  rw [← Polynomial.eval_map_apply,Polynomial.map_map]

/-- The polynomial equation f(x)=π w for a prescribed w, in the disk at a. -/
theorem root_lift [IsAdicComplete (Ideal.span {π}) R]
    (surj : Function.Surjective red) (ker : ∀ x, red x = 0 ↔ π ∣ x)
    {f : Polynomial R} {a : R} (ha : f.eval a = 0) (nd : red (f.derivative.eval a) ≠ 0)
    (w : R) : ∃ x : R, red x = red a ∧ f.eval x = π*w := by
  have zero := (ker π).mpr dvd_rfl
  let Z : MvPolynomial Unit R := C a + C π * X ()
  let F : MvPolynomial Unit R := ((slope f a).map C).eval Z * X () - C w
  have eq : map red F = C (-red w) + C (red (f.derivative.eval a)) * X () := by
    have z : map red Z = ((map red).comp C : R →+* MvPolynomial Unit K) a := by
      simp [Z,zero]
    unfold F
    rw [map_sub,map_mul,map_X,map_C,transform,z,Polynomial.eval_map_apply,
      RingHom.comp_apply,map_C,slope_eval ha,map_neg,sub_eq_add_neg,add_comm]
  obtain ⟨u,hu⟩ := scalar surj ker F _ _ nd eq
  let φ := eval (fun _ : Unit => u)
  have id : φ.comp C = RingHom.id R := RingHom.ext (fun x => eval_C _)
  change φ (((slope f a).map C).eval Z * X () - C w) = 0 at hu
  rw [map_sub,map_mul,transform,id,Polynomial.map_id] at hu
  change ((slope f a).eval (φ Z) * eval (fun _ : Unit => u) (X ()) -
    eval (fun _ : Unit => u) (C w)) = 0 at hu
  have hz : φ Z = a + π*u := by simp [φ,Z]
  rw [eval_X,eval_C,hz,sub_eq_zero] at hu
  refine ⟨a+π*u,by simp [zero],?_⟩
  rw [factor ha,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_C,add_sub_cancel_left,←hu]
  ring

variable [IsDomain R] {g : ℕ} [Fact (2*g+1).Prime] {ξ : R}
    [IsAdicComplete (Ideal.span {1-ξ}) R]

theorem disk (surj : Function.Surjective red) (ker : ∀ x, red x = 0 ↔ 1-ξ ∣ x)
    (hξ : IsPrimitiveRoot ξ (2*g+1)) (i : Fin g) (v : R) :
    ∃! x : R, red x = red (root ξ i.val) ∧ (G ξ g * H ξ g).eval x = (1-ξ)*v^2 := by
  have one := VariableOrbitProjectCyclotomic.one ker
  let _ : CharP K (2*g+1) := VariableOrbitProjectSimple.char hξ one
  obtain ⟨x,hx,eq⟩ := root_lift surj ker (eval_root ξ i)
    (VariableOrbitProjectSimple.simple one i) (v^2)
  exact ⟨x,⟨hx,eq⟩,fun _ h =>
    VariableOrbitProjectDisk.unique_at one (i:=i) h.1 hx (h.2.trans eq.symm)⟩


section
variable (surj : Function.Surjective red) (ker : ∀ x, red x = 0 ↔ 1-ξ ∣ x)
    (hξ : IsPrimitiveRoot ξ (2*g+1))

/-- The abscissa of P_i(v). -/
def abscissa (i : Fin g) (v : R) : R := (disk surj ker hξ i v).exists.choose

theorem residue (i : Fin g) (v : R) :
    red (abscissa surj ker hξ i v) = red (root ξ i.val) :=
  (disk surj ker hξ i v).exists.choose_spec.1

theorem equation (i : Fin g) (v : R) :
    (G ξ g * H ξ g).eval (abscissa surj ker hξ i v) = (1-ξ)*v^2 :=
  (disk surj ker hξ i v).exists.choose_spec.2

theorem at_zero (i : Fin g) : abscissa surj ker hξ i 0 = root ξ i.val := by
  exact (disk surj ker hξ i 0).unique (disk surj ker hξ i 0).exists.choose_spec
    ⟨rfl,by rw [eval_root,zero_pow (by decide : 2 ≠ 0),mul_zero]⟩

theorem at_neg (i : Fin g) (v : R) :
    abscissa surj ker hξ i (-v) = abscissa surj ker hξ i v := by
  exact (disk surj ker hξ i v).unique
    ⟨residue surj ker hξ i _,by rw [equation,neg_sq]⟩ (disk surj ker hξ i v).exists.choose_spec

end

#print axioms scalar
#print axioms root_lift
#print axioms disk
#print axioms residue
#print axioms equation
#print axioms at_zero
#print axioms at_neg

end
end Proofs.Beal.VariableOrbitProjectDiskExist
