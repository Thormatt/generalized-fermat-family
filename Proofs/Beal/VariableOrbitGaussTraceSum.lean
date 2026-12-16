module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic

/-! # Integral Gauss sums with the canonical trace phase -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussTraceSum
open Finset
noncomputable section
set_option maxHeartbeats 600000

def G (q : ℕ) [Fact q.Prime] {M : Type*} [Field M] [Finite M] [Algebra (ZMod q) M]
    {R : Type*} [CommRing R] (c : Mˣ → R) (ξ : R) : R :=
  let _ := Fintype.ofFinite Mˣ
  ∑ x : Mˣ, c x * ξ^(Algebra.trace (ZMod q) M (x:M)).val

def ψ (q : ℕ) [Fact q.Prime] (M : Type*) [Field M] [Finite M] [Algebra (ZMod q) M]
    {R : Type*} [CommRing R] {ξ : R} (hξ : ξ^q=1) : AddChar M R :=
  (AddChar.zmodChar q hξ).compAddMonoidHom (Algebra.trace (ZMod q) M).toAddMonoidHom

variable {q : ℕ} [Fact q.Prime] {M : Type*} [Field M] [Algebra (ZMod q) M]
    {R S : Type*} [CommRing R] [CommRing S] {ξ : R}

theorem apply [Finite M] (hξ : ξ^q=1) (x : M) :
    ψ q M hξ x = ξ^(Algebra.trace (ZMod q) M x).val := rfl

theorem sum [Finite M] [Fintype Mˣ] (c : Mˣ → R) (ξ : R) :
    G q c ξ = ∑ x : Mˣ, c x * ξ^(Algebra.trace (ZMod q) M (x:M)).val := by
  unfold G
  rw [Subsingleton.elim (Fintype.ofFinite Mˣ) (inferInstance : Fintype Mˣ)]

theorem map_G [Finite M] (f : R →+* S) (c : Mˣ → R) (ξ : R) :
    f (G q c ξ)=G q (fun x => f (c x)) (f ξ) := by
  let _ := Fintype.ofFinite Mˣ
  simp only [sum,map_sum,map_mul,map_pow]

theorem gauss [Fintype M] (hξ : ξ^q=1) (χ : MulChar M R) :
    G q (fun x : Mˣ => χ x) ξ = gaussSum χ (ψ q M hξ) := by
  classical
  let f : Mˣ ↪ M := ⟨((↑) : Mˣ → M),Units.val_injective⟩
  rw [sum,gaussSum,← sum_subset (subset_univ (univ.map f)) (by
    intro a _ ha
    have na : ¬ IsUnit a := by
      intro h
      exact ha (mem_map.mpr ⟨h.unit,mem_univ _,h.unit_spec⟩)
    rw [MulChar.map_nonunit _ na,zero_mul]),sum_map]
  rfl

#print axioms map_G
#print axioms gauss
end
end Proofs.Beal.VariableOrbitGaussTraceSum
