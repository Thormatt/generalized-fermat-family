module

public import Proofs.Beal.VariableOrbitProjectJet
import Mathlib.Tactic

/-! # A principal product over disjoint disks, including repeated points -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectProduct
open Polynomial VariableOrbitProjectPoint VariableOrbitProjectJet VariableOrbitProjectPair
open VariableOrbitProjectPrincipal
noncomputable section
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] {g q : ℕ} {f : k[X]} {z : Coordinates f}

/-- Two local points in the same disk may coincide. In that case
the polynomial modulus already records the extra order. -/
theorem local_product {u w : k} {Z : k[X]}
    (du : f.derivative.eval (Z.eval u) ≠ 0) (dw : f.derivative.eval (Z.eval w) ≠ 0)
    (curve : (X-C u)^q * (X-C w) ∣ f.comp Z - X^2)
    (vanish : (X-C u)^q * (X-C w) ∣ z.re.comp Z + X*z.im.comp Z) :
    z ∈ point f (Z.eval u) u ^ q * point f (Z.eval w) w := by
  by_cases e : u = w
  · subst w
    rw [← pow_succ] at curve vanish ⊢
    exact jet du curve vanish
  rw [Ideal.mul_eq_inf_of_isCoprime (separate_y f e).pow_left, Ideal.mem_inf]
  refine ⟨jet du ((dvd_mul_right _ _).trans curve) ((dvd_mul_right _ _).trans vanish),?_⟩
  simpa only [pow_one] using jet (n:=1) (z:=z) dw
    (by rw [pow_one]; exact (dvd_mul_left _ _).trans curve)
    (by rw [pow_one]; exact (dvd_mul_left _ _).trans vanish)

theorem on_curve {u : k} {Z : k[X]} (curve : X-C u ∣ f.comp Z - X^2) :
    f.eval (Z.eval u) = u^2 := by
  simpa only [IsRoot,eval_sub,eval_comp,eval_pow,eval_X,sub_eq_zero] using
    (dvd_iff_isRoot.mp curve)

theorem product (hq : 0 < q) {u w : Fin g → k} {Z : Fin g → k[X]}
    (nd : ∀ i, ∀ v ∈ ({u i,w i} : Set k), f.derivative.eval ((Z i).eval v) ≠ 0)
    (sep : ∀ i j, i ≠ j → ∀ v ∈ ({u i,w i} : Set k), ∀ t ∈ ({u j,w j} : Set k),
      (Z i).eval v ≠ (Z j).eval t)
    (curve : ∀ i, (X-C (u i))^q * (X-C (w i)) ∣ f.comp (Z i) - X^2)
    (vanish : ∀ i, (X-C (u i))^q * (X-C (w i)) ∣ z.re.comp (Z i) + X*z.im.comp (Z i))
    (mon : z.norm.Monic) (deg : z.norm.natDegree = g*(q+1)) :
    (∏ i, point f ((Z i).eval (u i)) (u i) ^ q *
      point f ((Z i).eval (w i)) (w i)) = Ideal.span {z} := by
  let a := fun i => (Z i).eval (u i)
  let b := fun i => (Z i).eval (w i)
  let I := fun i => point f (a i) (u i) ^ q * point f (b i) (w i)
  have cop : Pairwise fun i j => IsCoprime (I i) (I j) := by
    intro i j ne
    have part := sep i j ne
    exact IsCoprime.mul_left
      (IsCoprime.pow_left (IsCoprime.mul_right
        (IsCoprime.pow_right (separate_x f (part _ (by simp) _ (by simp))))
        (separate_x f (part _ (by simp) _ (by simp)))))
      (IsCoprime.mul_right
        (IsCoprime.pow_right (separate_x f (part _ (by simp) _ (by simp))))
        (separate_x f (part _ (by simp) _ (by simp))))
  have mem : z ∈ ∏ i, I i := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (by
      intro i _ j _ h; exact cop h)]
    refine Ideal.mem_iInf.mpr fun i => Ideal.mem_iInf.mpr fun _ => ?_
    exact local_product (nd i (u i) (by simp)) (nd i (w i) (by simp)) (curve i) (vanish i)
  have conjmem : star z ∈ ∏ i, point f (a i) (-(u i)) ^ q * point f (b i) (-(w i)) := by
    have h : star z ∈ Ideal.mapHom (starRingEnd _) (∏ i, I i) :=
      Ideal.mem_map_of_mem _ mem
    simpa only [I,map_prod,map_mul,map_pow,Ideal.mapHom_apply,conjugate] using h
  refine principal (a:=a) (b:=b) mem conjmem (paired (atX f) q ?_ ?_) mon deg
  · intro i
    apply pair _ (nd i (u i) (by simp))
    apply on_curve
    exact (dvd_pow_self _ hq.ne').trans ((dvd_mul_right _ _).trans (curve i))
  · intro i
    apply pair _ (nd i (w i) (by simp))
    exact on_curve ((dvd_mul_left _ _).trans (curve i))

#print axioms local_product
#print axioms on_curve
#print axioms product
end
end Proofs.Beal.VariableOrbitProjectProduct
