module

public import Proofs.Beal.VariableOrbitProjectProduct
public import Proofs.Beal.VariableOrbitProjectDiskExist
import Mathlib.Tactic

/-! # Geometric interpolation on the translated cyclotomic curve

The second point has the negative of the prescribed ordinate. Its
abscissa is unchanged. The principal product holds for any choices of
the two points satisfying the defining disk equations.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectGeometric
open Polynomial VariableOrbitProjectRoots VariableOrbitProjectPoint
open VariableOrbitProjectSection (base linear)
open VariableOrbitProjectSimple (scale)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {R K k : Type*} [CommRing R] [Field K] [Field k] {g s : ℕ}
    {ξ : R} {red : R →+* K}

abbrev curve (ι : R →+* k) (ξ : R) (g : ℕ) :=
  C ((ι (1-ξ))⁻¹) * (G ξ g * H ξ g).map ι

theorem degree [Nontrivial R] (ι : R →+* k) (ξ : R) (g : ℕ) :
    (curve ι ξ g).natDegree ≤ 2*g+1 := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_)
  rw [product,natDegree_neg]
  apply (natDegree_prod_le _ _).trans
  simp

private theorem scaled {π : R} {P Z : R[X]} {u w : R} {q : ℕ}
    (ι : R →+* k) (nz : ι π ≠ 0)
    (h : (X-C u)^q * (X+C w) ∣ P.comp Z - C π * X^2) :
    (X-C (ι u))^q * (X-C (-(ι w))) ∣
      (C (ι π)⁻¹ * P.map ι).comp (Z.map ι) - X^2 := by
  have h' := Polynomial.map_dvd ι h
  rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_sub,map_comp,Polynomial.map_mul,Polynomial.map_pow] at h'
  simp only [map_C,map_X] at h'
  have main := dvd_mul_of_dvd_right h' (C ((ι π)⁻¹))
  rw [mul_sub,←mul_assoc _ (C (ι π)),←C_mul,inv_mul_cancel₀ nz,C_1,one_mul] at main
  rwa [map_neg,sub_neg_eq_add,mul_comp,C_comp]

variable [IsDomain R] [hp : Fact (2*g+1).Prime]

omit [IsDomain R] in
private theorem uniformizer (hξ : IsPrimitiveRoot ξ (2*g+1))
    (ι : R →+* k) (hi : Function.Injective ι) : ι (1-ξ) ≠ 0 :=
  fun h => hξ.ne_one hp.out.one_lt (sub_eq_zero.mp (hi (h.trans (map_zero ι).symm))).symm

theorem simple (hξ : IsPrimitiveRoot ξ (2*g+1)) (one : red ξ = 1)
    (ι : R →+* k) (hi : Function.Injective ι) {i : Fin g} {a : R}
    (ha : red a = red (root ξ i.val)) :
    (curve ι ξ g).derivative.eval (ι a) ≠ 0 := by
  let _ : CharP K (2*g+1) := VariableOrbitProjectSimple.char hξ one
  have h := VariableOrbitProjectDisk.simple_map ι hi (hξ.ne_one hp.out.one_lt) one
    (i:=i) (z:=C a) (by rw [map_C,ha]) 0
  rwa [eval_C] at h

omit [IsDomain R] in
theorem on_curve (hξ : IsPrimitiveRoot ξ (2*g+1)) (ι : R →+* k)
    (hi : Function.Injective ι) {a u : R}
    (eq : (G ξ g * H ξ g).eval a = (1-ξ)*u^2) :
    (curve ι ξ g).eval (ι a) = (ι u)^2 := by
  have nz : ι (1-ξ) ≠ 0 := uniformizer hξ ι hi
  rw [curve,eval_C_mul,eval_map_apply,eq,map_mul,map_pow,←mul_assoc,inv_mul_cancel₀ nz,one_mul]

theorem pair (hξ : IsPrimitiveRoot ξ (2*g+1)) (one : red ξ = 1)
    (ι : R →+* k) (hi : Function.Injective ι) {i : Fin g} {a u : R}
    (ha : red a = red (root ξ i.val))
    (eq : (G ξ g * H ξ g).eval a = (1-ξ)*u^2) :
    point (curve ι ξ g) (ι a) (ι u) * point (curve ι ξ g) (ι a) (-(ι u)) =
      Ideal.span {atX (curve ι ξ g) (X-C (ι a))} :=
  VariableOrbitProjectPair.pair (on_curve hξ ι hi eq) (simple hξ one ι hi ha)

private theorem identify (hξ : IsPrimitiveRoot ξ (2*g+1)) (one : red ξ = 1)
    {i : Fin g} {a u : R} {Z : R[X]}
    (hz : Z.map red = C (red (root ξ i.val)))
    (ha : red a = red (root ξ i.val) ∧ (G ξ g * H ξ g).eval a = (1-ξ)*u^2)
    (dv : X-C u ∣ (G ξ g * H ξ g).comp Z - C (1-ξ) * X^2) :
    Z.eval u = a := by
  let _ : CharP K (2*g+1) := VariableOrbitProjectSimple.char hξ one
  apply VariableOrbitProjectDisk.unique_at one (i:=i) (VariableOrbitProjectDisk.disk hz u) ha.1
  rw [ha.2]
  simpa only [IsRoot,eval_sub,eval_comp,eval_C_mul,eval_pow,eval_X,sub_eq_zero]
    using dvd_iff_isRoot.mp dv

variable [IsAdicComplete (Ideal.span {1-ξ}) R]

theorem principal (surj : Function.Surjective red) (ker : ∀ x, red x = 0 ↔ 1-ξ ∣ x)
    (hξ : IsPrimitiveRoot ξ (2*g+1)) (deep : 2 ≤ s)
    (ι : R →+* k) (hi : Function.Injective ι) (W : Fin g → R) :
    ∃ U : Fin g → R, (∀ i, red (U i) = red (W i) / red (scale ξ g)) ∧
      let u := fun i => (1-ξ)^s * U i
      let w := fun i => (1-ξ)^(s+2*g) * W i
      ∀ a b : Fin g → R,
        (∀ i, red (a i) = red (root ξ i.val) ∧
          (G ξ g * H ξ g).eval (a i) = (1-ξ)*(u i)^2) →
        (∀ i, red (b i) = red (root ξ i.val) ∧
          (G ξ g * H ξ g).eval (b i) = (1-ξ)*(w i)^2) →
        ∃ z, (∏ i, point (curve ι ξ g) (ι (a i)) (ι (u i)) ^ (2*g+1) *
          point (curve ι ξ g) (ι (b i)) (-(ι (w i)))) = Ideal.span {z} := by
  obtain ⟨U,A,B,Z,ba,bb,last,rows⟩ :=
    VariableOrbitProjectCyclotomic.solve surj ker hξ deep W
  refine ⟨U,fun i => (rows i).1,?_⟩
  intro u w a b ha hb
  have one := VariableOrbitProjectCyclotomic.one ker
  let _ : CharP K (2*g+1) := VariableOrbitProjectSimple.char hξ one
  let z : Coordinates (curve ι ξ g) :=
    ⟨(base (1-ξ) ((1-ξ)^(s+2*g)) (G ξ g) A).map ι,
      (linear (1-ξ) ((1-ξ)^(s+2*g)) (G ξ g) B).map ι⟩
  have norm : z.norm.Monic ∧ z.norm.natDegree = g*(2*g+2) :=
    VariableOrbitProjectNorm.section_degree ι _ _ (degree ι ξ g)
      (G_monic ξ g) (G_degree ξ g) ba bb last
  have left (i : Fin g) : ((Z i).map ι).eval (ι (u i)) = ι (a i) := by
    rw [eval_map_apply]
    exact congrArg ι (identify hξ one (rows i).2.1 (ha i)
      ((dvd_pow_self _ hp.out.ne_zero).trans ((dvd_mul_right _ _).trans (rows i).2.2.2.1)))
  have right (i : Fin g) : ((Z i).map ι).eval (-(ι (w i))) = ι (b i) := by
    rw [←map_neg,eval_map_apply]
    apply congrArg ι
    refine identify hξ one (rows i).2.1 ⟨(hb i).1,by rw [neg_sq,(hb i).2]⟩ ?_
    rw [map_neg,sub_neg_eq_add]
    exact (dvd_mul_left _ _).trans (rows i).2.2.2.1
  have disk (i : Fin g) (v : k) (hv : v ∈ ({ι (u i),-(ι (w i))} : Set k)) :
      ∃ x : R, ((Z i).map ι).eval v = ι x ∧ red x = red (root ξ i.val) := by
    rcases hv with h | h
    · exact ⟨a i,h.symm ▸ left i,(ha i).1⟩
    · exact ⟨b i,(Set.mem_singleton_iff.mp h).symm ▸ right i,(hb i).1⟩
  have main : (∏ i, point (curve ι ξ g) (((Z i).map ι).eval (ι (u i))) (ι (u i)) ^ (2*g+1) *
        point (curve ι ξ g) (((Z i).map ι).eval (-(ι (w i)))) (-(ι (w i)))) =
      Ideal.span {z} := by
    refine VariableOrbitProjectProduct.product (u:=fun i => ι (u i)) (w:=fun i => -(ι (w i)))
      (Z:=fun i => (Z i).map ι) (by omega) ?_ ?_ ?_ ?_ norm.1 norm.2
    · intro i v hv
      obtain ⟨x,eq,hx⟩ := disk i v hv
      rw [eq]
      exact simple hξ one ι hi hx
    · intro i j ne v hv t ht
      obtain ⟨x,e,hx⟩ := disk i v hv
      obtain ⟨y,d,hy⟩ := disk j t ht
      rw [e,d]
      exact fun h => ne (VariableOrbitProjectSimple.inj one
        (hx.symm.trans ((congrArg red (hi h)).trans hy)))
    · exact fun i => scaled ι (uniformizer hξ ι hi) (rows i).2.2.2.1
    · intro i
      simpa only [u,w,z,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_sub,
        map_C,map_X,map_comp,map_neg,sub_neg_eq_add] using
        Polynomial.map_dvd ι (rows i).2.2.2.2
  exact ⟨z,by simpa only [left,right] using main⟩

#print axioms degree
#print axioms simple
#print axioms on_curve
#print axioms pair
#print axioms principal
end
end Proofs.Beal.VariableOrbitProjectGeometric
