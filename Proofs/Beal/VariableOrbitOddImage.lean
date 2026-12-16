module

public import Proofs.Beal.VariableOrbitOddSlope
public import Proofs.Beal.VariableBothFrobenius
import all Proofs.Beal.VariableFrobenius
import Mathlib.Tactic

/-! # Recover the exact slope from a large stabilizer of the quotient class -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddImage
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField Polynomial VariableSlope
open VariableOrbitOddSlopeDegree (part)
open VariableFrobenius (denominator_coprime integral_cross sigma sigma_gen polynomial_dvd)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z p) (lt : q < p)
    {a b : ℤ} (cop : IsCoprime a b)

def Repeat (q : ℕ) (a b : ℤ) (z w : K) : Prop :=
  ∃ y : K, ((a+b*w)*(b+a*z))/((b+a*w)*(a+b*z)) = y^q

include hz lt
theorem separate (i j : (ZMod p)ˣ) (ne : i ≠ j) :
    IsCoprime ((q:𝓞 K)^2)
      (hz.toInteger^(i:ZMod p).val - hz.toInteger^(j:ZMod p).val) := by
  let k := (i:ZMod p)-j
  have nk : k ≠ 0 := sub_ne_zero.mpr (mt Units.ext ne)
  have kh : k.val.Coprime p := (hp.out.coprime_iff_not_dvd.mpr
    fun h => nk (by simpa using (ZMod.natCast_eq_zero_iff k.val p).mpr h)).symm
  have hd := (hz.pow_of_coprime _ kh).toInteger_sub_one_dvd_prime'
  have hj := (hz.toInteger_isPrimitiveRoot.isUnit hp.out.ne_zero).pow (j:ZMod p).val
  have hjk : hz.toInteger^(i:ZMod p).val = hz.toInteger^(j:ZMod p).val * hz.toInteger^k.val := by
    rw [←pow_add]
    apply pow_eq_pow_of_modEq _ hz.toInteger_isPrimitiveRoot.pow_eq_one
    rw [←ZMod.natCast_eq_natCast_iff]
    simp [k]
  have pq : IsCoprime (q:𝓞 K) (p:𝓞 K) := by
    simpa using ((Nat.coprime_primes hq.out hp.out).mpr lt.ne).isCoprime.intCast (R:=𝓞 K)
  apply pq.pow_left.of_isCoprime_of_dvd_right
  rw [hjk,←mul_sub_one,hj.mul_left_dvd]
  exact hd

include cop
theorem ratio (i : (ZMod p)ˣ)
    (rep : Repeat q a b z (z^(i:ZMod p).val)) :
    (q:𝓞 K)^2 ∣
      (part q (a:𝓞 K) b).eval (hz.toInteger^(i:ZMod p).val) *
        (part q (b:𝓞 K) a).eval hz.toInteger -
      (part q (b:𝓞 K) a).eval (hz.toInteger^(i:ZMod p).val) *
        (part q (a:𝓞 K) b).eval hz.toInteger := by
  let w := hz.toInteger^(i:ZMod p).val
  let u : 𝓞 K := (a+b*w)*(b+a*hz.toInteger)
  let v : 𝓞 K := (b+a*w)*(a+b*hz.toInteger)
  have nc : IsCoprime (q:𝓞 K) v :=
    (denominator_coprime (hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime i)) lt cop).mul_right
      (denominator_coprime hz lt cop.symm)
  have r := integral_cross hz lt (u:=u) nc rep
  dsimp only [u,v,w] at r
  simp only [map_mul,map_add,map_intCast,map_pow,sigma_gen,mul_pow] at r
  simp only [VariableOrbitOddSlopeDegree.eval]
  rw [pow_right_comm hz.toInteger (i:ZMod p).val]
  convert r using 1
  ring

/-- No global qth root of the original quotient is needed. It suffices
that enough conjugates represent the same class as that quotient. -/
theorem cross (hl : 2 < q) (s : Finset (ZMod p)ˣ) (many : 2*q < s.card)
    (rep : ∀ i ∈ s, Repeat q a b z (z^(i:ZMod p).val)) :
    crossDifference q (a:ZMod (q^2)) b = 0 := by
  have h := VariableOrbitOddSlope.equal (hq.out.odd_of_ne_two hl.ne') cop hz.toInteger s
    (fun i => hz.toInteger^(i:ZMod p).val) many
    (fun i _ j _ => separate hz lt i j) (fun i hi => ratio hz lt cop i (rep i hi))
  let f := part q a b - part q b a
  have hv : (q:𝓞 K)^2 ∣ aeval hz.toInteger f := by
    simpa only [f,part,map_sub,map_mul,map_add,map_pow,aeval_C,aeval_X,
      algebraMap_int_eq,Int.coe_castRingHom,eval_mul,eval_add,eval_pow,eval_X,eval_C] using h
  have hr : ∀ t : ℤ, (q : ZMod (q^2)) * (t : ZMod (q^2)) = 0 ↔ (t : ZMod q) = 0 := by
    intro t
    rw [← Int.cast_natCast,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,
      ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,sq]
    exact mul_dvd_mul_iff_left (by exact_mod_cast hq.out.ne_zero : (q : ℤ) ≠ 0)
  have hu : IsCoprime (a : ZMod q) (b : ZMod q) := cop.intCast
  apply VariableWrap.crossDifference_zero hl lt
  · simpa only [ne_eq,hr] using hu.ne_zero_or_ne_zero
  simpa only [f,part,crossDifference,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_add,map_C,map_X,Int.coe_castRingHom] using polynomial_dvd hz hv

#print axioms separate
#print axioms ratio
#print axioms cross

end
end Proofs.Beal.VariableOrbitOddImage
