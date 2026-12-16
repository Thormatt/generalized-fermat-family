module

public import Proofs.Beal.VariableOrbitGaussInduct
public import Proofs.Beal.VariableOrbitRayRamification
import Mathlib.Tactic

/-! # Transfer the local digit bound through an integral Witt embedding -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussThick
open NumberField IsDedekindDomain VariableAmbient VariableWitt VariableIntegral
open VariableOrbitRayResidue VariableOrbitGaussTraceSum
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6000

variable {q k : ℕ} [hq : Fact q.Prime]
    {M : Type*} [Field M] [Finite M] [CharP M q]
    {E : Type*} [Field E] [NumberField E]
    (g : E →+* T q M)

def teich (q : ℕ) [Fact q.Prime] (M : Type*) [Field M] [Finite M] [CharP M q] :
    M →* order q M :=
  (algebraMap (W q M) (order q M)).toMonoidHom.comp (WittVector.teichmuller q)

theorem teich_red (x : M) : residue q M (teich q M x)=x :=
  (residue_base (liftRoot q x)).trans (residue_liftRoot q x)

omit [NumberField E] in
theorem injective : Function.Injective (integer g) := by
  intro x y e
  have h := congrArg (fun a : order q M => (a:T q M)) e
  exact RingOfIntegers.coe_injective (g.injective h)

theorem power {n : ℕ} {z : 𝓞 E} (hz : z ∈ (prime g).asIdeal^n) :
    (uniformizer q M)^n ∣ integer g z := by
  have le : (prime g).asIdeal.map (integer g) ≤ Ideal.span {uniformizer q M} := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    exact Ideal.mem_span_singleton.mpr (VariableOrbitRayRamification.pi_dvd ((mem g a).mp ha))
  have hm := Ideal.mem_map_of_mem (integer g) hz
  rw [Ideal.map_pow] at hm
  have h := Ideal.pow_right_mono le n hm
  rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h

theorem parameter {ζ : 𝓞 E} (hξ : g (ζ:E)=ξ q M) :
    integer g (ζ-1)=uniformizer q M := by
  apply Subtype.ext
  rw [integer_val,RingOfIntegers.coe_eq_algebraMap,map_sub,map_one,map_sub,map_one]
  exact congrArg (fun u => u - 1) hξ

omit [NumberField E] in
theorem primitive {ζ : 𝓞 E} (hξ : g (ζ:E)=ξ q M) : IsPrimitiveRoot ζ q := by
  have h : IsPrimitiveRoot (integer g ζ) q := by
    apply IsPrimitiveRoot.of_map_of_injective (f:=(order q M).val) _ Subtype.val_injective
    change IsPrimitiveRoot (g (ζ:E)) q
    rw [hξ]
    exact ξ_primitive q M
  exact IsPrimitiveRoot.of_map_of_injective h (injective g)

variable [Algebra (ZMod q) M]

theorem upper {ζ : 𝓞 E} (h : IsPrimitiveRoot ζ q) (r : red g ζ=1)
    (d : integer g (ζ-1) ∣ uniformizer q M) {c : Mˣ → 𝓞 E}
    (fixed : ∀ x, (c x)^(Nat.card M)=c x)
    (res : ∀ x : Mˣ, red g (c x) * (x:M)^k=1)
    (pos : 0<k) (lt : k<Nat.card M-1) :
    G q c ζ ∉ (prime g).asIdeal^((Nat.digits q k).sum+1) := by
  intro bad
  have hp := h.map_of_injective (injective g)
  have val := (pow_dvd_pow_of_dvd d _).trans (power g bad)
  rw [map_sub,map_one,map_G] at val
  apply VariableOrbitGaussInduct.upper (teich q M) (residue q M) teich_red hp.pow_eq_one
    (hp.ne_one hq.out.one_lt) r (c:=fun x => integer g (c x)) _ res pos lt val
  intro x
  rw [←map_pow,fixed]

#print axioms power
#print axioms primitive
#print axioms upper
end
end Proofs.Beal.VariableOrbitGaussThick
