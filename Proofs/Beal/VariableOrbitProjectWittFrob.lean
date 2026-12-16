module

public import Proofs.Beal.VariableOrbitProjectResidue
public import Proofs.Beal.VariableOrbitWittInclude
import Mathlib.Tactic

/-! # Frobenius on the cyclotomic Witt order and its fraction field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectWittFrob
noncomputable section

open VariableWitt (W ρ)
open VariableAmbient VariableIntegral VariableOrbitProjectResidue
open VariableOrbitWittInclude (root integer compose)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6000

variable (q : ℕ) [hq : Fact q.Prime] (K : Type*) [Field K] [Finite K] [CharP K q]
local notation "lift" => VariableOrbitWittInclude.ext q

theorem stable (i : K →+* K) (x : order q K) : lift i (x : T q K) ∈ order q K := by
  obtain ⟨x,hx⟩ := x
  change lift i x ∈ order q K
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    obtain rfl : a = ξ q K - 1 := ha
    rw [map_sub,VariableOrbitWittInclude.root,map_one]
    exact Algebra.self_mem_adjoin_singleton _ _
  | algebraMap a =>
    change lift i (incl q K a) ∈ order q K
    rw [integer]
    exact (order q K).algebraMap_mem _
  | add a b _ _ ha hb => rw [map_add]; exact (order q K).add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact (order q K).mul_mem ha hb

def restrict (i : K →+* K) : order q K →+* order q K :=
  ((lift i).comp (order q K).val.toRingHom).codRestrict (order q K) (stable q K i)

def φ : order q K →+* order q K := restrict q K (frobenius K q)

theorem compat (x : order q K) : (φ q K x : T q K) = lift (frobenius K q) (x : T q K) := rfl

def automorphism : order q K ≃+* order q K :=
  let e := RingEquiv.ofBijective (frobenius K q)
    (Finite.injective_iff_bijective.mp (frobenius K q).injective)
  { φ q K with
    invFun := restrict q K e.symm.toRingHom
    left_inv := fun a => Subtype.ext (compose q e.toRingHom e.symm.toRingHom e.symm_apply_apply a)
    right_inv := fun a => Subtype.ext (compose q e.symm.toRingHom e.toRingHom e.apply_symm_apply a) }

theorem automorphism_apply (x : order q K) : automorphism q K x = φ q K x := rfl

theorem fix : φ q K (xiOrder q K) = xiOrder q K := by
  apply Subtype.ext
  rw [compat,xi_val,VariableOrbitWittInclude.root]

theorem coefficient (a : W q K) :
    φ q K (algebraMap (W q K) (order q K) a) =
      algebraMap (W q K) (order q K) (WittVector.map (frobenius K q) a) :=
  Subtype.ext (integer q (frobenius K q) a)

theorem residue (x : order q K) : red q K (φ q K x) = (red q K x)^q := by
  obtain ⟨a,dv⟩ := approx q K x
  have d := map_dvd (φ q K) dv
  rw [map_sub,map_one,fix,map_sub,coefficient] at d
  have h := (ker q K _).mpr dv
  have h' := (ker q K _).mpr d
  rw [map_sub,red_coeff,sub_eq_zero] at h h'
  rw [h,h']
  rfl

/-- A full orbit of the residue Frobenius fixes the entire cyclotomic field. -/
theorem period [Algebra (ZMod q) K] (x : T q K) :
    (lift (frobenius K q))^[Module.finrank (ZMod q) K] x = x := by
  let d := Module.finrank (ZMod q) K
  let σ := lift (frobenius K q)
  have a (u : K) : (frobenius K q)^[d] u = u := by
    let _ := Fintype.ofFinite K
    rw [←coe_iterateFrobenius,iterateFrobenius_def]
    have size : Fintype.card K = q^d := by
      rw [←Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=ZMod q),Nat.card_zmod]
    rw [←size,FiniteField.pow_card]
  let f : W q K →+* W q K := WittVector.map (frobenius K q)
  have b (u : W q K) : f^[d] u = u := by
    ext n
    have h : Function.Semiconj (fun y : W q K => y.coeff n) f (frobenius K q) :=
      fun y => WittVector.map_coeff _ _ _
    exact (h.iterate_right d u).trans (a _)
  have e : σ^d = RingHom.id (T q K) := by
    apply AdjoinRoot.ringHom_ext
    · apply IsFractionRing.ringHom_ext (A:=W q K)
      intro u
      have h : Function.Semiconj (incl q K) f σ := fun y => (integer q _ y).symm
      change σ^[d] (incl q K u) = incl q K u
      rw [← h.iterate_right d u,b]
    · exact Function.iterate_fixed (VariableOrbitWittInclude.root q (frobenius K q)) d
  exact DFunLike.congr_fun e x

#print axioms automorphism
#print axioms compat
#print axioms fix
#print axioms coefficient
#print axioms residue
#print axioms period

end
end Proofs.Beal.VariableOrbitProjectWittFrob
