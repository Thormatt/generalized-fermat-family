module

public import Proofs.Beal.VariableOrbitMassMultiplicity
public import Proofs.Beal.VariableOrbitMassReduction
public import Proofs.Beal.VariableOrbitMassNonzero
public import Proofs.Beal.VariableOrbitBridgeLoss
import Mathlib.Tactic

/-! # A failed Bernoulli row forces a whole Frobenius orbit in a restricted resultant -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassFailure
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset Polynomial
open VariableOrbitMassIntegral (F)
open VariableOrbitMassNonzero (Norm)
open VariableOrbitBernoulliParity (col)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitProgressionConvolution (M)
variable {p q n d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [CharP K q]
set_option maxHeartbeats 2600000

omit hp hq [CharP K q] in
theorem half {h : ℕ} {z : K} (pos : 0 < h) (ne : (-1:K)≠1) (root : z^h= -1) :
    ∃ d : ℕ, 0 < d ∧ orderOf z=2*d ∧ (∃ m : ℕ, Odd m ∧ h=d*m) ∧ z^d= -1 := by
  have dv : orderOf z ∣ 2*h := orderOf_dvd_of_pow_eq_one (by rw [pow_mul',root,neg_one_sq])
  have nd : ¬ orderOf z ∣ h := fun dd => ne (root.symm.trans (orderOf_dvd_iff_pow_eq_one.mp dd))
  have ev : Even (orderOf z) := by
    by_contra odd
    exact nd ((Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp odd)).dvd_of_dvd_mul_left dv)
  obtain ⟨d,ed⟩ := even_iff_two_dvd.mp ev
  have od := Nat.pos_of_dvd_of_pos dv (by omega)
  have dp : 0 < d := by omega
  rw [ed] at dv
  have div := (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp dv
  obtain ⟨m,hm⟩ := div
  have mo : Odd m := by
    apply Nat.not_even_iff_odd.mp
    intro me
    obtain ⟨k,hk⟩ := even_iff_two_dvd.mp me
    apply nd
    exact ⟨k,by rw [hm,hk,ed];ring⟩
  refine ⟨d,dp,ed,⟨m,mo,hm⟩,?_⟩
  have sq : (z^d)^2=1 := by rw [←pow_mul,mul_comm,←ed,pow_orderOf_eq_one]
  exact (sq_eq_one_iff.mp sq).resolve_left fun eq => by
    have := orderOf_le_of_pow_eq_one dp eq
    omega

omit hp in
theorem force {z : K} (ord : orderOf z=2*d) (dp : 0<d)
    (f : ℤ[X]) (root : z^d= -1) (zero : eval z (f.map (Int.castRingHom K))=0) :
    (q:ℤ)^orderOf (q:ZMod (2*d)) ∣ resultant (X^d+1) f := by
  classical
  let T := range (orderOf (q:ZMod (2*d)))
  let a (i : ℕ) := z^(q^i)
  have inj : Set.InjOn a ↑T := by
    intro i hi j hj eq
    have live := orderOf_pos_iff.mp (show 0<orderOf z by omega)
    have e := live.pow_eq_pow_iff_modEq.mp eq
    rw [ord,←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow] at e
    exact pow_injOn_Iio_orderOf (mem_range.mp hi) (mem_range.mp hj) e
  have size : (T.image a).card=orderOf (q:ZMod (2*d)) := by
    rw [card_image_of_injOn inj]
    exact card_range _
  have all (g : ℤ[X]) (hg : eval z (g.map (Int.castRingHom K))=0) :
      ∀ x ∈ T.image a, eval x (g.map (Int.castRingHom K))=0 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    let σ := iterateFrobenius K q i
    have fix : σ.comp (Int.castRingHom K)=Int.castRingHom K := Subsingleton.elim _ _
    have e := eval_map_apply (p:=g.map (Int.castRingHom K)) σ z
    rw [Polynomial.map_map,fix,hg,_root_.map_zero,iterateFrobenius_def] at e
    exact e
  rw [←size]
  exact VariableOrbitMassMultiplicity.monic (q:=q) _ f (T.image a)
    (by simpa only [C_1] using monic_X_pow_add_C (1:ℤ) dp.ne')
    (all _ (by simp [root])) (all f zero)

theorem witness {g : (ZMod p)ˣ} (large : 2<p) (lt : p<q) (gen : orderOf g=p-1)
    (odd : Odd n) (small : n<q) (bad : ¬ row p q n ∣ M p q) :
    ∃ d : ℕ, 0 < d ∧ (∃ m : ℕ, Odd m ∧ (p-1)/2=d*m) ∧
      (q:ℤ)^orderOf (q:ZMod (2*d)) ∣ Norm g n d := by
  let L := AlgebraicClosure (ZMod q)
  have qo := hq.out.odd_of_ne_two (large.trans lt).ne'
  have fail : ¬ IsCoprime (col q g n) (X^((p-1)/2)+1) :=
    fun yes => bad ((VariableOrbitBernoulliOdd.criterion large qo gen _).mpr yes)
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (ZMod q) L] at fail
  push Not at fail
  obtain ⟨z,hz,hr⟩ := fail
  have ne : (-1:L)≠1 := by
    intro e
    have s : (2:L)=0 := by rw [←one_add_one_eq_two];exact (congrArg (·+(1:L)) e.symm).trans (neg_add_cancel _)
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (large.trans lt)
      ((CharP.cast_eq_zero_iff L q _).mp (by simpa))
  simp only [map_add,map_pow,aeval_X,map_one,add_eq_zero_iff_eq_neg] at hr
  obtain ⟨d,dp,ord,shape,root⟩ := half (by omega) ne hr
  refine ⟨d,dp,shape,force ord dp (F g n) root ?_⟩
  have f : (algebraMap (ZMod q) L).comp (Int.castRingHom (ZMod q))=Int.castRingHom L :=
    Subsingleton.elim _ _
  rw [←f,←Polynomial.map_map,VariableOrbitMassReduction.reduced g lt odd.pos small,
    eval_map,←aeval_def,map_mul,hz,mul_zero]

#print axioms half
#print axioms force
#print axioms witness

end
end Proofs.Beal.VariableOrbitMassFailure
