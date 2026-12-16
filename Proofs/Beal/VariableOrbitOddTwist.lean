module

public import Proofs.Beal.VariableOrbitOddImage
public import Proofs.Beal.VariableOrbitRayQuotientAction
import all Proofs.Beal.VariableFrobenius
import Mathlib.Tactic

/-! # A ratio of short powers gives a polynomial identity over Z modulo q squared -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddTwist
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField Polynomial
open VariableOrbitOddSlopeDegree (part)
open VariableOrbitRayQuotientAction renaming X → ratio
open VariableFrobenius (denominator_coprime integral_cross sigma_gen polynomial_dvd)
variable {p q m n : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z p) (lt : q < p)

def side {R : Type*} [CommRing R] (q m n : ℕ) (a b u v : R) : R[X] :=
  (part q a b).comp (Polynomial.X^m) * (part q u v).comp (Polynomial.X^n)

theorem degree {R : Type*} [CommRing R] [Nontrivial R] (q m n : ℕ) (a b u v : R) :
    (side q m n a b u v).natDegree ≤ 2*q*(m+n) := by
  unfold side
  refine natDegree_mul_le.trans ((Nat.add_le_add natDegree_comp_le natDegree_comp_le).trans ?_)
  rw [natDegree_X_pow,natDegree_X_pow,mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (VariableOrbitOddSlopeDegree.degree _ _ _))
    (Nat.mul_le_mul_right _ (VariableOrbitOddSlopeDegree.degree _ _ _))

theorem short {R : Type*} [CommRing R] [Nontrivial R] {P : R[X]}
    (dv : cyclotomic p R ∣ P) (size : P.natDegree < p-1) : P = 0 := by
  obtain ⟨H,rfl⟩ := dv
  by_cases h : H=0
  · rw [h,mul_zero]
  have mon := cyclotomic.monic p R
  rw [natDegree_mul' (by rw [mon.leadingCoeff,one_mul];exact leadingCoeff_ne_zero.mpr h),
    natDegree_cyclotomic,Nat.totient_prime hp.out] at size
  omega

include hz lt
theorem identity {a b u v : ℤ} (hab : IsCoprime a b) (huv : IsCoprime u v)
    (mp : m.Coprime p) (np : n.Coprime p)
    (size : 2*q*(m+n)<p-1)
    (rep : ∃ y : K, ratio a b (z^m) / ratio u v (z^n) = y^q) :
    side q m n (a:ZMod (q^2)) b (v:ZMod (q^2)) u =
      side q m n (b:ZMod (q^2)) a (u:ZMod (q^2)) v := by
  let t := hz.toInteger
  let U : 𝓞 K := (a+b*t^m)*(v+u*t^n)
  let V : 𝓞 K := (b+a*t^m)*(u+v*t^n)
  have nc : IsCoprime (q:𝓞 K) V :=
    (denominator_coprime (hz.pow_of_coprime m mp) lt hab).mul_right
      (denominator_coprime (hz.pow_of_coprime n np) lt huv.symm)
  have pow : ∃ y : K, (U:K)/V = y^q := by
    obtain ⟨y,hy⟩ := rep
    refine ⟨y,?_⟩
    rw [←hy]
    change ((a+b*z^m)*(v+u*z^n))/((b+a*z^m)*(u+v*z^n)) = _
    simp only [ratio,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have r := integral_cross hz lt nc pow
  dsimp only [U,V,t] at r
  simp only [map_mul,map_add,map_intCast,map_pow,sigma_gen,mul_pow] at r
  let f := side q m n a b v u - side q m n b a u v
  have h : (q:𝓞 K)^2 ∣ aeval hz.toInteger f := by
    simp only [f,side,part,add_comp,pow_comp,mul_comp,C_comp,X_comp,
      map_sub,map_mul,map_add,map_pow,aeval_C,aeval_X,algebraMap_int_eq,Int.coe_castRingHom]
    rw [pow_right_comm hz.toInteger m q,pow_right_comm hz.toInteger n q]
    convert r using 1
    ring
  let _ : Fact (1 < q^2) := ⟨one_lt_pow₀ hq.out.one_lt (by decide)⟩
  rw [←sub_eq_zero]
  apply short (p:=p)
  · simpa only [f,side,part,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_add,map_comp,map_C,map_X,Int.coe_castRingHom] using polynomial_dvd hz h
  exact (natDegree_sub_le _ _).trans_lt ((max_le (degree _ _ _ _ _ _ _)
    (degree _ _ _ _ _ _ _)).trans_lt size)

#print axioms degree
#print axioms short
#print axioms identity

end
end Proofs.Beal.VariableOrbitOddTwist
