module

public import Proofs.Beal.VariableOrbitOddDefect
public import Proofs.Beal.VariableOrbitJacobiExtract
import all Proofs.Beal.VariableQuotient
import Mathlib.Tactic

/-! # Products of conjugate quotients from odd polynomial relations -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddRelation
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset NumberField VariableClassAction
open VariableOrbitGroupPolynomial (ev ev_term ev_repr)
open VariableOrbitProgressionConvolution (R M z_sq coeff_pack)
open VariableOrbitBernoulliParity (col)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitProgressionBase (read write raw read_write target output)
open VariableOrbitOddDefect (defect)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q

section Tables
open Polynomial

theorem divide (large : 2<p) {g : U} (hg : orderOf g=p-1)
    {P : F[X]} (h : defect q g ∣ P) :
    row p q 1 ∣ ev g P * M p q := by
  let W : F[X] := X^((p-1)/2)+1
  let A := col q g 1
  have a : ev g A = row p q 1 := ev_repr hg (ZMod.card_units p) _
  have w : ev g W * M p q = 0 := by
    unfold W M
    rw [map_add,map_one,VariableOrbitBernoulliOdd.flip large hg]
    linear_combination -z_sq p q
  have dv : EuclideanDomain.gcd W A ∣ P :=
    (dvd_gcd (EuclideanDomain.gcd_dvd_left W A) (EuclideanDomain.gcd_dvd_right W A)).trans h
  obtain ⟨b,hb⟩ := dv
  rw [EuclideanDomain.gcd_eq_gcd_ab] at hb
  have e := congrArg (ev g) hb
  rw [map_mul,map_add,map_mul,map_mul,a] at e
  refine ⟨ev g (EuclideanDomain.gcdB W A) * ev g b * M p q,?_⟩
  rw [e]
  linear_combination ev g (EuclideanDomain.gcdA W A) * ev g b * w

theorem entry (s j : U) (a : F) :
    (MonoidAlgebra.single s⁻¹ a * M p q).coeff j⁻¹ =
      (if j=s then a else 0)-(if j= -s then a else 0) := by
  have h : (j/s)⁻¹ = s * j⁻¹ := by simp [div_eq_mul_inv]
  have f : j/s = -1 ↔ j = -s := by rw [div_eq_iff_eq_mul,neg_one_mul]
  rw [MonoidAlgebra.coeff_single_mul_apply,inv_inv,←h,target]
  simp only [div_eq_one,f,mul_sub,mul_ite,mul_one,mul_zero]

theorem table (large : 2<p) (ne : p ≠ q) {g : U} (hg : orderOf g=p-1)
    (S : Finset ℕ) (idx e : ℕ → ℕ)
    (dv : defect q g ∣ ∑ i ∈ S, C (e i : F)*X^(idx i)) :
    ∃ L : U → ℕ, ∀ j : U,
      ((∑ i : U, (i:ZMod p).val * L (j*i)) +
        ∑ i ∈ S, if j= -(g^idx i)⁻¹ then e i else 0) ≡
        (∑ i ∈ S, if j=(g^idx i)⁻¹ then e i else 0) [MOD q] := by
  have unit : IsUnit (MonoidAlgebra.single (1:U) (p:F)) := by
    refine isUnit_iff_dvd_one.mpr ⟨MonoidAlgebra.single 1 (p:F)⁻¹,?_⟩
    rw [MonoidAlgebra.single_mul_single,one_mul,
      mul_inv_cancel₀ (VariableOrbitUniversalCut.prime_ne ne),MonoidAlgebra.one_def]
  have h := divide large hg dv
  rw [← unit.mul_left_dvd,VariableOrbitOddTarget.scaled ne] at h
  obtain ⟨b,hb⟩ := h
  refine ⟨fun i => write b (i:ZMod p).val, fun j => ?_⟩
  have eq := congrArg (fun t : R p q => t.coeff j⁻¹) hb.symm
  change (raw p q * b).coeff j⁻¹ = _ at eq
  rw [←read_write b,output] at eq
  have term (i : ℕ) : (MonoidAlgebra.single (g^idx i) (e i : F) * M p q).coeff j⁻¹ =
      (if j=(g^idx i)⁻¹ then (e i : F) else 0) -
      (if j= -(g^idx i)⁻¹ then (e i : F) else 0) := by
    simpa only [inv_inv] using entry (g^idx i)⁻¹ j (e i : F)
  simp only [raw,coeff_pack,map_sum,ev_term,sum_mul,MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply,term,sum_sub_distrib] at eq
  rw [←ZMod.natCast_eq_natCast_iff]
  simpa only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero] using
    (eq_sub_iff_add_eq.mp eq)

end Tables

section Collect
variable {G : Type*} [CommGroup G] (f : (ZMod p)ˣ → G)

theorem collect (S : Finset ℕ) (e : ℕ → ℕ) (u : ℕ → U) :
    (∏ j : U, f j ^ (∑ i ∈ S, if j=u i then e i else 0)) =
    ∏ i ∈ S, (f (u i))^(e i) := by
  simp_rw [←prod_pow_eq_pow_sum]
  rw [prod_comm]
  apply prod_congr rfl
  intro i _
  have ite_pow (j : U) :
      f j ^ (if j=u i then e i else 0) = (if j=u i then f j ^ e i else 1) := by split <;> simp
  simp only [ite_pow,prod_ite_eq',mem_univ,ite_true]

theorem vanishes (large : 2<p) (odd : Odd q) (ne : p ≠ q) {g : U} (hg : orderOf g=p-1)
    (S : Finset ℕ) (idx e : ℕ → ℕ)
    (dv : defect q g ∣ ∑ i ∈ S, Polynomial.C (e i : F)*Polynomial.X^(idx i))
    (kill : ∀ j, f j^q=1) (inv : ∀ j, f (-j)=(f j)⁻¹)
    (relations : ∀ b : U, ∏ i : U, f (b*i⁻¹)^(i:ZMod p).val=1) :
    ∏ i ∈ S, f ((g^idx i)⁻¹)^(e i) = 1 := by
  obtain ⟨L,h⟩ := table large ne hg S idx e dv
  have a := (VariableOrbitJacobiLinear.translate f L).symm
  simp only [relations,one_pow,prod_const_one] at a
  have eq := congrArg (fun v : U → G => ∏ j, v j)
    (funext (fun j => pow_eq_pow_of_modEq (h j) (kill j)))
  simp only [pow_add,prod_mul_distrib,a,one_mul,collect,inv,inv_pow,prod_inv_distrib] at eq
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←odd.coprime_two_right]
  apply Nat.dvd_gcd <;> apply orderOf_dvd_of_pow_eq_one
  · simp only [←prod_pow,pow_right_comm _ _ q,kill,one_pow,prod_const_one]
  · rw [sq,mul_eq_one_iff_eq_inv]
    exact eq.symm

end Collect

open VariableOrbitRaySlopeCharacter (aut root)
open VariableOrbitRayQuotientAction (X map_X transport)
open FractionalIdeal VariableQuotient
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)

omit hq in
include hz in
theorem of_relation (large : 2<p) (odd : Odd q) (cop : q.Coprime p)
    (S : Finset ℕ) (σ : ℕ → K ≃+* K) (e : ℕ → ℕ)
    {a b : ℤ} {I : (FI K)ˣ} (nz : X a b z ≠ 0)
    (hr : (I:FI K)^q=spanSingleton (𝓞 K)⁰ (X a b z))
    (fix : ∏ i ∈ S, action K (σ i) (ClassGroup.mk K I) ^ e i = 1) :
    ∃ y : K, ∏ i ∈ S, X a b (σ i z) ^ e i = y^q := by
  have principal : ClassGroup.mk K (∏ i ∈ S, ideal K (σ i) I ^ e i)=1 := by
    simpa only [map_prod,map_pow,←action_mk] using fix
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff] at principal
  obtain ⟨y,hy⟩ := principal
  have h : (↑(∏ i ∈ S, ideal K (σ i) I ^ e i) : FI K)^q =
      spanSingleton (𝓞 K)⁰ (∏ i ∈ S, X a b (σ i z) ^ e i) := by
    rw [←Units.coeHom_apply,map_prod,←prod_pow,map_prod]
    apply prod_congr rfl
    intro i _
    rw [map_pow,Units.coeHom_apply,pow_right_comm _ _ q,transport _ hr,map_X,map_pow]
  rw [hy,←map_pow] at h
  obtain ⟨u,hu⟩ := spanSingleton_eq_spanSingleton.mp h
  apply VariableOrbitRayQuotientPower.of_form (hp.out.odd_of_ne_two large.ne') odd cop
  · apply prod_ne_zero_iff.mpr
    intro i _
    rw [←map_X]
    exact pow_ne_zero _ ((_root_.map_ne_zero (σ i)).mpr nz)
  · rw [map_prod,←prod_inv_distrib]
    apply prod_congr rfl
    intro i _
    rw [map_pow,←inv_pow]
    exact congrArg (fun x : K => x^e i)
      (conjugate_ratio (hz.map_of_injective (σ i).injective) a b)
  · exact ⟨u,y,hu.symm⟩

include hz in
theorem product (large : 2<p) (odd : Odd q) (cop : q.Coprime p)
    {g : U} (hg : orderOf g=p-1) (S : Finset ℕ) (idx e : ℕ → ℕ)
    (co : ∀ i ∈ S, i.Coprime p)
    (hi : ∀ i ∈ S, ((g^idx i : U) : ZMod p) * i = 1)
    (dv : defect q g ∣ ∑ i ∈ S, Polynomial.C (e i : F)*Polynomial.X^(idx i))
    {a b c : ℤ} (hgcd : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p=c^q) (hc : c≠0) :
    ∃ y : K, ∏ i ∈ S, X a b (z^i)^(e i) = y^q := by
  have hpo := hp.out.odd_of_ne_two large.ne'
  obtain ⟨I,hr,kill,inv⟩ := quotient_ideal hpo odd.pos.ne' hz hgcd he hc
  have ann := VariableOrbitJacobiFull.annihilate hz large odd.pos.ne'
    (coprime_inputs hp.out.ne_zero hgcd he) hr
  let f (i : U) := action K (aut K i) (ClassGroup.mk K I)
  have tors (i) : f i^q=1 := by rw [show f i=_ from rfl,←map_pow,kill,map_one]
  have neg (i : U) : f (-i)=(f i)⁻¹ := by
    unfold f
    rw [←mul_neg_one i,map_mul,VariableOrbitJacobiConjugate.conjugation hz,map_mul,
      MulAut.mul_apply,action_inverted K _ I inv,map_inv]
  have ne : p ≠ q := by
    rintro rfl
    exact hp.out.ne_one (by simpa only [Nat.Coprime,Nat.gcd_self] using cop)
  have eq := vanishes f large odd ne hg S idx e dv tors neg
    (VariableOrbitJacobiLinearSum.relations ann)
  let σ (i : ℕ) := aut K ((g^idx i)⁻¹)
  have act (i) (h : i ∈ S) : σ i z = z^i := by
    have u : (g^idx i)⁻¹ = ZMod.unitOfCoprime i (co i h) := by
      rw [inv_eq_iff_mul_eq_one]
      apply Units.ext
      rw [Units.val_mul,ZMod.coe_unitOfCoprime,hi i h,Units.val_one]
    unfold σ
    rw [root hz,u,ZMod.coe_unitOfCoprime,ZMod.val_natCast,hz.eq_orderOf,pow_mod_orderOf]
  obtain ⟨y,hy⟩ := of_relation hz large odd cop S σ e
    (VariableOrbitRayQuotientAction.nonzero hpo hz he hc) hr eq
  refine ⟨y,Eq.trans ?_ hy⟩
  exact prod_congr rfl (fun i h => by rw [act i h])

#print axioms divide
#print axioms table
#print axioms vanishes
#print axioms of_relation
#print axioms product

end
end Proofs.Beal.VariableOrbitOddRelation
