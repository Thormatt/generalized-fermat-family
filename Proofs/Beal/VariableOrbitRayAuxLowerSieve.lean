module

public import Proofs.Beal.VariableOrbitRayAuxLower
import Mathlib.Tactic

/-! # Exclude inverse classes jointly at several residue fields -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxLowerSieve
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset NumberField VariableUnits VariableRealFactor
open VariableOrbitRayAuxRepresentatives (Rep recover)
open VariableOrbitRayAuxLower (Y Allowed Match localize)
open VariableOrbitRayAuxVirtualDual (Spans)
open VariableOrbitRayAuxDirect (Test)
variable {p q ℓ : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [hℓ : Fact ℓ.Prime]
    {K : Type*} [Field K] [NumberField K] {z : K} (hz : IsPrimitiveRoot z p)
    {I : Type*} [Fintype I] {T : I → O K} {e : I → ZMod q} {k : Bool}

/-- A prime and set of places can be chosen after fixing both the class
and the denominator branch. -/
def Excludes (T : I → O K) (k : Bool) (e : I → ZMod q) : Prop :=
  ∀ u : O K, Rep T u e → ∀ {a b : ℤ}, IsCoprime a b → ∀ n : ℕ,
    (p:O K)^n * quadratic hz a b ≠ (if k then delta hz else 1)*u

theorem test (span : Spans q T)
    (joint : ∀ k : Bool, ∀ e : I → ZMod q, e ≠ 0 → Excludes hz T k e) :
    Test hz q := by
  intro u hv r hr hd a b hab H hH n eq
  by_cases zero : u = 0
  · exact ⟨0,zero.trans (zero_pow hq.out.ne_zero).symm⟩
  obtain ⟨e,rep⟩ := span u zero hv r hr hd
  apply recover rep
  by_contra ne
  rcases hH with h|h
  · exact joint false e ne u rep hab n (h ▸ eq)
  exact joint true e ne u rep hab n (h ▸ eq)

variable {L : Type*} [Field L] {D : Type*} [CommMonoid D] {J : Type*}

theorem exclude (ι : ZMod ℓ →+* L) (σ : L →* D)
    (kill : ∀ y : L, y ≠ 0 → σ (y^q) = 1) (np : (p:L) ≠ 0)
    (d : J → L) (nd : ∀ j, d j ≠ 0) (w : I → J → D)
    (tables : ∀ j, ∃ φ : O K →+* L, φ (delta hz) = d j ∧
      ∀ i, φ (T i) ≠ 0 ∧ σ (φ (T i)) = w i j)
    (clear : ¬ Match ι σ d w k e) : Excludes hz T k e :=
  fun _ rep _ _ hab n eq => clear (localize hz ι σ kill np d nd w tables rep hab n eq)

omit hq in
theorem pairs (ι : ZMod ℓ →+* L) (σ : L →* D) (d : J → L) (w : I → J → D)
    (clear : ∀ x : Option (ZMod ℓ), Allowed x → ∃ j j',
      Y ι k x (d j) ≠ 0 ∧ Y ι k x (d j') ≠ 0 ∧
      σ (Y ι k x (d j)) * ∏ i, w i j ^ (e i).val ≠
      σ (Y ι k x (d j')) * ∏ i, w i j' ^ (e i).val) :
    ¬ Match ι σ d w k e := by
  rintro ⟨x,c,ok,h⟩
  obtain ⟨j,j',hj,hj',ne⟩ := clear x ok
  exact ne ((h j hj).trans (h j' hj').symm)

variable [Algebra (ZMod ℓ) L] [FiniteDimensional (ZMod ℓ) L]

def symbol (q ℓ : ℕ) [Fact ℓ.Prime] (L : Type*) [Field L] [Algebra (ZMod ℓ) L] :
    L →* ZMod ℓ := (Algebra.norm (ZMod ℓ)) ^ ((ℓ-1)/q)

omit hq in
theorem kill (dv : q ∣ ℓ-1) (y : L) (ny : y ≠ 0) :
    symbol q ℓ L (y^q) = 1 := by
  rw [symbol,MonoidHom.pow_apply,map_pow,←pow_mul,Nat.mul_div_cancel' dv]
  exact ZMod.pow_card_sub_one_eq_one (Algebra.norm_ne_zero_iff.mpr ny)

theorem by_norm (dv : q ∣ ℓ-1) (np : (p:L) ≠ 0)
    (d : J → L) (nd : ∀ j, d j ≠ 0) (w : I → J → ZMod ℓ)
    (tables : ∀ j, ∃ φ : O K →+* L, φ (delta hz) = d j ∧
      ∀ i, φ (T i) ≠ 0 ∧ symbol q ℓ L (φ (T i)) = w i j)
    (clear : ¬ Match (algebraMap (ZMod ℓ) L) (symbol q ℓ L) d w k e) :
    Excludes hz T k e :=
  exclude hz _ _ (kill dv) np d nd w tables clear

#print axioms test
#print axioms exclude
#print axioms pairs
#print axioms kill
#print axioms by_norm

end
end Proofs.Beal.VariableOrbitRayAuxLowerSieve
