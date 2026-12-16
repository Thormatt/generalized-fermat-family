module

public import Proofs.Beal.VariableOrbitGaussThick
public import Proofs.Beal.VariableOrbitGaussTraceSupport
public import Proofs.Beal.VariableOrbitGaussTraceResidue
public import Proofs.Beal.VariableOrbitGaussOrder
import Mathlib.Tactic

/-! # The exact digit-sum formula in arbitrary residue degree

Apply the upper bounds to complementary characters. The product is the
field size and the two digit sums add to its order. Both bounds must be
equalities.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussNonsplit
open NumberField IsDedekindDomain WithZero VariableAmbient
open VariableOrbitRayResidue VariableOrbitGaussTraceSum
open VariableOrbitGaussThick (upper primitive parameter)
open VariableOrbitGaussTraceResidue (fixed fixed_inverse inverse associated_inverse)
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6000

theorem saturated {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : HeightOneSpectrum R) {a b : R} {m n : ℕ}
    (ua : a ∉ P.asIdeal^(m+1)) (ub : b ∉ P.asIdeal^(n+1))
    (prod : a*b ∈ P.asIdeal^(m+n)) : multiplicity P.asIdeal (Ideal.span {a})=m := by
  have na : a≠0 := fun h => ua (h.symm ▸ Ideal.zero_mem _)
  have nb : b≠0 := fun h => ub (h.symm ▸ Ideal.zero_mem _)
  rw [←P.intValuation_le_pow_iff_mem,P.intValuation_eq_exp_neg_multiplicity na,exp_le_exp] at ua
  rw [←P.intValuation_le_pow_iff_mem,P.intValuation_eq_exp_neg_multiplicity nb,exp_le_exp] at ub
  rw [←P.intValuation_le_pow_iff_mem,map_mul,P.intValuation_eq_exp_neg_multiplicity na,
    P.intValuation_eq_exp_neg_multiplicity nb,←exp_add,exp_le_exp] at prod
  omega

variable {q k : ℕ} [hq : Fact q.Prime]
    {M : Type*} [Field M] [Finite M] [CharP M q] [Algebra (ZMod q) M]
    {E : Type*} [Field E] [NumberField E]
    (g : E →+* T q M)

theorem multiplicity_eq {ζ : 𝓞 E} (hξ : g (ζ:E)=ξ q M)
    {c : Mˣ →* (𝓞 E)ˣ} (nc : c≠1) (res : ∀ x : Mˣ, red g (c x) * (x:M)^k=1)
    (pos : 0<k) (lt : k<Nat.card M-1) :
    multiplicity (prime g).asIdeal (Ideal.span {G q (fun x => (c x:𝓞 E)) ζ}) =
      (Nat.digits q k).sum := by
  have h := primitive g hξ
  have r := red_xi g ζ hξ
  have d := parameter g hξ
  have ua := upper g h r (dvd_of_eq d) (fixed c) res pos lt
  have hi : IsPrimitiveRoot (ζ^(q-1)) q :=
    h.pow_of_coprime _ (by
      rw [Nat.coprime_comm]
      exact (Nat.coprime_self_sub_right hq.out.one_lt.le).mpr (Nat.coprime_one_right _))
  have di := (map_dvd (integer g) (associated_inverse h).dvd).trans (dvd_of_eq d)
  have ub := upper g hi (by rw [map_pow,r,one_pow]) di (fixed_inverse c)
    (inverse (red g) c lt.le res) (by omega) (by omega)
  apply saturated (prime g) ua ub
  rw [VariableOrbitGaussTraceSupport.product h nc]
  have ram := (VariableOrbitGaussOrder.ramified (prime g)
    (VariableOrbitRayRamification.first g ζ hξ) h.pow_eq_one).2
  have card : Nat.card M=q^Module.finrank (ZMod q) M :=
    (Module.natCard_eq_pow_finrank (K:=ZMod q)).trans (by rw [Nat.card_zmod])
  rw [card,VariableOrbitGaussDigits.complement (by rw [←card];omega : k<q^Module.finrank (ZMod q) M),
    Nat.cast_pow,Nat.mul_comm, pow_mul]
  exact Ideal.pow_mem_pow ram _

#print axioms saturated
#print axioms multiplicity_eq
end
end Proofs.Beal.VariableOrbitGaussNonsplit
