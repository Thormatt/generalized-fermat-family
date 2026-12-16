module

public import Proofs.Beal.VariableOrbitUnitLocal
public import Proofs.Beal.VariableSplitSymbolSupport
public import Proofs.Beal.VariableOrbitSymbolAway
public import Proofs.Beal.VariableOrbitSymbolTower
import Mathlib.Tactic

/-! # Inertia of the weighted cyclotomic cochains

An arbitrary array of coefficients works. The signed arguments give
vanishing at all finite places away from p and q, including those above
two when both primes are odd. The q-adic order condition is separate.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUnitSupport
open NumberField IsDedekindDomain VariableSplitSymbolCochain
open VariableOrbitSymbolKummer VariableOrbitSymbolTower VariableSplitCocycle
open VariableOrbitUnitTarget (Argument)
open VariableOrbitSymbolRestriction (sum)
noncomputable section
set_option maxHeartbeats 850000

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {M : Type*} [Field M] [NumberField M]
    {E : Type*} [Field E] [Algebra E M] {ξ α β γ : M}

theorem zero (v : HeightOneSpectrum (𝓞 M)) (d : Data q Gal(M/E) ξ α β γ)
    (arg : Argument p q (α^q)) (hp : (p:𝓞 M) ∉ v.asIdeal) (hq : (q:𝓞 M) ∉ v.asIdeal)
    {g : Gal(M/E)} (hg : g ∈ v.asIdeal.inertia Gal(M/E)) :
    alternating d.c d.m d.n g = 0 := by
  obtain ⟨ha,hb⟩ := VariableOrbitUnitLocal.finite v arg hp
  rw [←d.pair] at hb
  obtain ⟨hm,hn,hc⟩ := VariableSplitSymbolSupport.zero v d hq ha hb hg
  simp [alternating,hm,hn,hc]

variable {L : Type*} [Field L] [Algebra E L] [Algebra L M] [IsScalarTower E L M]
    {I : Type*} [Fintype I] {a b c : I → M}
    (D : ∀ i, Data q Gal(M/E) ξ (a i) (b i) (c i)) (w : I → ZMod q)
    (arg : ∀ i, Argument p q (a i ^ q))

include arg

theorem supported (v : HeightOneSpectrum (𝓞 M))
    (hp : (p:𝓞 M) ∉ v.asIdeal) (hq : (q:𝓞 M) ∉ v.asIdeal)
    (g : Gal(M/L)) (hg : g ∈ v.asIdeal.inertia Gal(M/L)) :
    -sum D w (lower E L M g) = 0 := by
  have h : lower E L M g ∈ v.asIdeal.inertia Gal(M/E) :=
    Ideal.mem_inertia.mpr (fun x => Ideal.mem_inertia.mp hg x)
  rw [neg_eq_zero,sum]
  exact Finset.sum_eq_zero fun i _ => by rw [zero v (D i) (arg i) hp hq h,mul_zero]

variable [NumberField L] [IsGalois L M]

theorem weighted {x : Lˣ} (h : Represents ξ (fun g => -sum D w (lower E L M g)) x)
    (v : HeightOneSpectrum (𝓞 L)) (hp : (p:𝓞 L) ∉ v.asIdeal) (hq : (q:𝓞 L) ∉ v.asIdeal) :
    (q:ℤ) ∣ WithZero.log (v.valuation L (x:L)) := by
  let : v.asIdeal.IsPrime := v.isPrime
  obtain ⟨⟨P,hP,hOver⟩⟩ := v.asIdeal.nonempty_primesOver (S:=𝓞 M)
  let r : HeightOneSpectrum (𝓞 M) := ⟨P,hP,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have : r.asIdeal.LiesOver v.asIdeal := hOver
  rw [Ideal.mem_of_liesOver r.asIdeal v.asIdeal,map_natCast] at hp hq
  exact VariableOrbitSymbolAway.downstairs h v r.asIdeal (supported D w arg r hp hq)

#print axioms zero
#print axioms supported
#print axioms Proofs.Beal.VariableOrbitUnitSupport.weighted
end
end Proofs.Beal.VariableOrbitUnitSupport
