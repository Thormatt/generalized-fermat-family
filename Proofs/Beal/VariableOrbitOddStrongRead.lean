module

public import Proofs.Beal.VariableOrbitOddStrongCanonical
public import Proofs.Beal.VariableOrbitOddResidue
import Mathlib.Tactic

/-! # A weighted reading from the primitive prime valuations -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddStrongRead
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset NumberField Polynomial
open VariableOrbitOddCanonical (labels valid index weight injective at_index)
open VariableOrbitOddSlopeDegree (part)
open VariableOrbitOddProduct (coprime_part relation)
open VariableOrbitOddExpansion (extract digit)
open VariableOrbitRayAuxPackedReduction (reduction generator)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {R : Type*} [Field R]

open VariableOrbitOddStrongLocal (Good)
open VariableOrbitOddResidue (divide zero nonzero)
variable [Algebra (ZMod q) R]
variable {K : Type*} [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
  {z : K} (hz : IsPrimitiveRoot z p) {w : R} (hw : IsPrimitiveRoot w p) (lt : q<p)
  {a b : ℤ}

include hz hw lt
theorem weighted (hl : 2<q) (cop : IsCoprime a b)
    (h : a^p+b^p≠0) (good : Good p q a b) {D : ℤ[X]}
    (eq : part q a b - part q b a = C (q:ℤ)*D) :
    ∑ i : (ZMod p)ˣ, ((i:ZMod p).val:R) *
        (aeval (w^index i) D / aeval (w^index i) (part q b a)) = 0 := by
  have rep := VariableOrbitOddStrongCanonical.power hz lt hl cop h good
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

#print axioms weighted

end
end Proofs.Beal.VariableOrbitOddStrongRead
