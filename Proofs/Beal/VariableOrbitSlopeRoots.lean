module

public import Proofs.Beal.VariableOrbitSlopePeriod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! # Splitting the half-period polynomial into distinct reciprocal traces -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeRoots
open Polynomial Finset VariableOrbitSlopeChebyshev
noncomputable section
set_option maxHeartbeats 1650000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "h" => ((q-1)/2)
abbrev I (q : ℕ) := Fin ((q-1)/2-1)

theorem generator (q : ℕ) [Fact q.Prime] : ∃ g : ZMod q, IsPrimitiveRoot g (q-1) := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod q)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hx
  exact ⟨x,IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hx)⟩

def seed (g : Q) (i : I q) := g^(i.val+1)
def point (g : Q) (i : I q) := VariableOrbitSlopeChebyshev.trace (seed g i)

variable {g : ZMod q} (prim : IsPrimitiveRoot g (q-1))
include prim

theorem valid (i : I q) : seed g i≠0 ∧ seed g i≠1 ∧ seed g i≠ -1 := by
  have len := i.isLt
  have pos := Nat.sub_pos_of_lt hq.out.one_lt
  have ng : g≠0 := by
    intro eq
    have w := prim.pow_eq_one
    rw [eq,zero_pow pos.ne'] at w
    exact zero_ne_one w
  have ns : (seed g i)^2 ≠ 1 := by
    rw [seed,←pow_mul]
    intro eq
    have := prim.pow_inj (show (i.val+1)*2<q-1 by omega) pos (eq.trans (pow_zero _).symm)
    omega
  exact ⟨pow_ne_zero _ ng,fun e => ns (by rw [e,one_pow]),fun e => ns (by rw [e];ring)⟩

theorem injective : Function.Injective (point g) := by
  intro i j e
  have hi := i.isLt
  have hj := j.isLt
  have a := (valid prim i).1
  have b := (valid prim j).1
  unfold point VariableOrbitSlopeChebyshev.trace at e
  have ab : (seed g i - seed g j)*(seed g i * seed g j-1) = 0 := by
    field_simp at e
    linear_combination e
  rcases mul_eq_zero.mp ab with eq|eq
  · have := prim.pow_inj (show i.val+1<q-1 by omega) (show j.val+1<q-1 by omega)
      (sub_eq_zero.mp eq)
    exact Fin.ext (by omega)
  rw [sub_eq_zero,seed,seed,←pow_add] at eq
  have := prim.pow_inj (show i.val+1+(j.val+1)<q-1 by omega)
    (Nat.sub_pos_of_lt hq.out.one_lt) (eq.trans (pow_zero _).symm)
  omega

theorem factor (odd : Odd q) :
    (U h : Q[X]) = ∏ i : I q, (X-C (point g i)) := by
  have base : 0<h := by
    obtain ⟨k,e⟩ := odd
    have := hq.out.two_le
    omega
  have m := polynomial (K:=Q) (h-1)
  rw [Nat.sub_add_cancel base] at m
  let V : Q[X] := ∏ i : I q, (X-C (point g i))
  have mon : V.Monic := monic_prod_X_sub_C (point g) univ
  have sz : V.natDegree=h-1 := by
    unfold V
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [I]
  change (U h : Q[X]) = V
  by_contra contra
  have nz := sub_ne_zero.mpr contra
  have size : (U h : Q[X]).degree=V.degree := by
    rw [degree_eq_natDegree m.1.ne_zero,degree_eq_natDegree mon.ne_zero,m.2,sz]
  have b := degree_sub_lt_right size mon.ne_zero (m.1.trans mon.symm)
  rw [degree_eq_natDegree nz,degree_eq_natDegree mon.ne_zero,sz] at b
  apply nz
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (injective prim) ?_ ?_
  · intro i
    obtain ⟨nu,ne,neg⟩ := valid prim i
    have root : (U h).eval (point g i)=0 := VariableOrbitSlopePeriod.root odd nu ne neg
    rw [eval_sub,root]
    unfold V
    rw [eval_prod,prod_eq_zero (mem_univ i) (by simp),sub_self]
  simpa [I] using (WithBot.coe_lt_coe.mp b)

#print axioms generator
#print axioms valid
#print axioms injective
#print axioms factor

end
end Proofs.Beal.VariableOrbitSlopeRoots
