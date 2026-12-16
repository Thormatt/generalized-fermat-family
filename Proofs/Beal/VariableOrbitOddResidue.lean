module

public import Proofs.Beal.VariableOrbitOddCanonical
public import Proofs.Beal.VariableOrbitOddProduct
public import Proofs.Beal.VariableOrbitRayAuxPackedReduction
import Mathlib.Tactic

/-! # Read a Jacobi quotient product at every primitive residue -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddResidue
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset NumberField Polynomial
open VariableOrbitOddCanonical (power labels valid index weight injective at_index)
open VariableOrbitOddSlopeDegree (part)
open VariableOrbitOddProduct (coprime_part relation)
open VariableOrbitOddExpansion (extract digit)
open VariableOrbitRayAuxPackedReduction (reduction generator)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {R : Type*} [Field R]

theorem divide (S : Finset ℕ) (V B : ℕ → R)
    (nz : ∀ i ∈ S, B i ≠ 0) (h : digit S B V = 0) :
    ∑ i ∈ S, V i / B i = 0 := by
  apply mul_right_cancel₀ (prod_ne_zero_iff.mpr nz)
  rw [sum_mul,zero_mul,←h,digit]
  exact sum_congr rfl (fun i hi => by
    rw [←mul_prod_erase S B hi,←mul_assoc,div_mul_cancel₀ _ (nz i hi)])

theorem zero [Algebra (ZMod q) R] : (q:R) = 0 := by
  rw [←map_natCast (algebraMap (ZMod q) R),ZMod.natCast_self,map_zero]

variable [Algebra (ZMod q) R]
variable {K : Type*} [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
  {z : K} (hz : IsPrimitiveRoot z p) {w : R} (hw : IsPrimitiveRoot w p) (lt : q<p)
  {a b : ℤ} (hab : IsCoprime a b)

include hz hw lt
omit [IsCMField K] in
theorem nonzero (hab : IsCoprime a b) :
    aeval w (part q b a) ≠ 0 := by
  let φ := reduction hz hw
  have h := (coprime_part hz lt hab (Nat.coprime_one_left p)).map φ.toRingHom
  change IsCoprime (φ (q:𝓞 K)) (φ (aeval (hz.toInteger^1) (part q b a))) at h
  rw [map_natCast,zero (q:=q),←aeval_algHom_apply,pow_one,show φ hz.toInteger=w from generator hz hw] at h
  exact (isCoprime_zero_left.mp h).ne_zero

theorem weighted (hl : 2<q) {c : ℤ} (hgcd : Int.gcd (Int.gcd a b) c = 1)
    (he : a^p+b^p=c^q) (hc : c≠0) {D : ℤ[X]}
    (eq : part q a b - part q b a = C (q:ℤ)*D) :
    ∑ i : (ZMod p)ˣ, ((i:ZMod p).val:R) *
        (aeval (w^index i) D / aeval (w^index i) (part q b a)) = 0 := by
  have cop := VariableQuotient.coprime_inputs hp.out.ne_zero hgcd he
  have rep := power hz lt hl hgcd he hc
  have r := relation hz lt cop (labels p) (weight p) valid rep
  let V (i : ℕ) := aeval (hz.toInteger^i) D
  have dv := extract (Nat.cast_ne_zero.mpr hq.out.ne_zero) (labels p)
    (fun i => aeval (hz.toInteger^i) (part q a b))
    (fun i => aeval (hz.toInteger^i) (part q b a)) V (weight p)
    (fun i _ => by unfold V;rw [←map_sub,eq,map_mul,aeval_C,map_natCast])
    (fun i h => coprime_part hz lt cop (valid i h)) r
  have red := map_dvd (reduction hz hw).toRingHom dv
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_natCast,zero (q:=q),
    zero_dvd_iff,digit,V,map_sum,map_mul,map_prod,←aeval_algHom_apply,map_pow,generator] at red
  have nz (i : ℕ) (h : i ∈ labels p) : aeval (w^i) (part q b a) ≠ 0 :=
    nonzero hz (hw.pow_of_coprime i (valid i h)) lt cop
  have out := divide (labels p) (fun i => (weight p i:R) * aeval (w^i) D) _ nz red
  rw [labels,sum_image injective.injOn] at out
  simpa only [at_index,mul_div_assoc] using out

#print axioms nonzero
#print axioms weighted

end
end Proofs.Beal.VariableOrbitOddResidue
