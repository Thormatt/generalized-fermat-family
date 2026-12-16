module

public import Proofs.Beal.VariableOrbitBadDivision
public import Proofs.Beal.VariableSplitWeightCriterion
import Mathlib.Tactic

/-! # Descent with a separate local torsion depth at each place

The first power-class test uses every place. At the second test the
index map sel w chooses any family of these places, separately at each
exceptional weight w. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBadDescent
open VariableCover VariableLocalization VariableSplitThirdChain VariableSplitStable
open VariableSplitTameCompare (Twice)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

/-- A second division needs nonresonance only where it is used and
only for a positive division depth of the local branch generator. -/
def Safe {I : Type*} {P : ℕ → Type*} (q g : ℕ) (S : Finset ℕ) (ℓ : I → ℕ)
    (sel : ∀ w, P w → I) : Prop :=
  ∀ w ∈ S, ∀ j : P w, 0 < ℓ (sel w j) → (g:ZMod q)^(w+ℓ (sel w j))≠g

/-- Missing global weights are 0 and the negatives of the local depths. -/
def Missing {I C : Type*} [CommGroup C] (g : ℕ) (ℓ : I → ℕ) (σ : C →* C) (x : C) : Prop :=
  ∀ a : ℕ, (a=0 ∨ ∃ v, ℓ v=a) → σ x ^ (g^a:ℕ)=x → x=1

private theorem absent {q g j n : ℕ} [Fact q.Prime]
    {C H : Type*} [CommGroup C] [CommGroup H] (σ : C →* C) (π : C →* H)
    (x : C) (tor : x^q=1) (wt : σ x ^ (g^n:ℕ)=x)
    (miss : σ x ^ (g^j:ℕ)=x → x=1) (localWeight : π (σ x)^(g^j:ℕ)=π x) :
    π x=1 := by
  by_contra nz
  have ne : π (σ x) ≠ 1 := fun e => nz (by rw [←localWeight,e,one_pow])
  have rel := congrArg π wt
  rw [map_pow] at rel
  have gt : (σ x)^q=1 := by rw [←map_pow,tor,map_one]
  have lt : (π (σ x))^q=1 := by rw [←map_pow,gt,map_one]
  have eq := VariableSplitMulti.eigen_eq lt ne (localWeight.trans rel.symm)
  exact nz (by rw [miss ((pow_eq_pow_of_modEq
    ((ZMod.natCast_eq_natCast_iff ..).mp eq) gt).trans wt),map_one])

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E] [CharZero E] {d : k}
  [IsDedekindDomain (Cover q d)] [Fact (Irreducible (branchPoly d))]
  (r : k) (hr : IsPrimitiveRoot r q) (β : E) (hb : β^2=algebraMap k E d)
  (σ : E →+* E) (X : ClassGroup (Cover q d)) (m : ℕ)

local notation "G" => ClassGroup (Cover q d)
local notation "δ" => D (rotateClass (d:=d) r hr.pow_eq_one)
local notation "χ" => signedCharacter q β hb

variable (cop : (Module.finrank k E).Coprime q) (g : ℕ) (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (s : k →+* k) (sd : s d=d) (sr : s r=r^g)
    (ext : σ.comp (algebraMap k E)=(algebraMap k E).comp s) (sb : σ β=β)
    (fixed : classMap q s sd X = X)
    {I : Type*} {K : I → Type*} [∀ v, Field (K v)] [∀ v, CharZero (K v)]
    (e b : ∀ v, K v) [∀ v, IsDedekindDomain (Cover q (e v))]
    (i : ∀ v, k →+* K v) (fe : ∀ v, i v d=e v) (f : ∀ v, E →+* K v)
    (sq : ∀ v, (f v).comp (algebraMap k E)=i v)
    (h : ∀ v, b v ^ 2=e v) (ne : ∀ v, b v≠0) (sign : ∀ v, f v β=b v)
    (u : ∀ v, K v →+* K v) (ub : ∀ v, u v (b v)=b v) (uf : ∀ v x, f v (σ x)=u v (f v x))

local notation "φ" => powerMap q σ
local notation "π" => fun v => powerMap q (f v)

variable (A : ∀ v, ClassGroup (Cover q (e v)))
    (root : ∀ v, classMap q (i v) (fe v) X=A v^(q^m:ℕ))
    (ℓ : I → ℕ) (W : ∀ v, ClassGroup (Cover q (e v)))
    (lift : ∀ v, (D (rotateClass (d:=e v) (i v r)
      (hr.map_of_injective (i v).injective).pow_eq_one))^[ℓ v] (W v)=generator q (b v) (h v))
    (nz : ∀ v, VariableSplitSigned.signedCharacter q (h v) (ne v) (W v)≠1)
    (test : ∃ v, ∀ a : ℤ, VariableSplitSigned.signedCharacter q (h v) (ne v) (A v) ≠
      (VariableSplitSigned.signedCharacter q (h v) (ne v) (W v))^a)
    (S : Finset ℕ) (tests : VariableSplitWeights.Tests q S)
    {P : ℕ → Type*} (sel : ∀ w, P w → I) (safe : Safe q g S ℓ sel)
    (missing : ∀ Q : ClassGroup (Cover q d), Missing g ℓ (powerMap q σ) (signedCharacter q β hb Q))
    (line : ℕ → PowerClasses q E → Prop)
    (kernel : ∀ Q : ClassGroup (Cover q d), (∀ v, powerMap q (f v) (signedCharacter q β hb Q)=1) →
      ∃ t : ℕ → PowerClasses q E, signedCharacter q β hb Q=∏ w ∈ S, t w ∧
        ∀ w ∈ S, line w (t w) ∧ powerMap q σ (t w)=t w^(g^w:ℕ))
    (block : ∀ w ∈ S, ∀ Q : ClassGroup (Cover q d), line w (signedCharacter q β hb Q) →
      signedCharacter q β hb Q≠1 →
      (∀ j : P w, Twice r hr (i (sel w j)) (fe (sel w j)) Q) → False)

include cop gen sr ext sb fixed sq sign ub uf root lift nz test tests safe missing kernel block in
theorem excluded : False := by
  have weight (n : ℕ) (Q : G) (eq : δ^[n] Q=X) : φ (χ Q) ^ (g^n:ℕ) = χ Q :=
    VariableSplitTameWeight.weight r hr β hb g s sd sr σ ext sb n Q (by rw [eq,fixed])
  have compat (v : I) (x : k) : i v (s x)=u v (i v x) := by
    have a (y : k) : f v (algebraMap k E y)=i v y := DFunLike.congr_fun (sq v) y
    have b : σ (algebraMap k E x)=algebraMap k E (s x) := DFunLike.congr_fun ext x
    rw [←a,←b,uf,a]
  have vanish (n : ℕ) (Q : G) (lt : n < (q-1)*m) (eq : δ^[n] Q=X) (v : I) :
      (π) v (χ Q)=1 := by
    apply absent (q:=q) (C:=PowerClasses q E) (H:=PowerClasses q (K v))
      φ ((π) v) (χ Q) (VariableKernel.classes_exponent _) (weight n Q eq)
      (missing Q (ℓ v) (.inr ⟨v,rfl⟩))
    have cm (c : PowerClasses q E) : (π) v (φ c)=powerMap q (u v) ((π) v c) := by
      obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective (powers q E) c
      rw [←hz]
      exact congrArg (QuotientGroup.mk' (powers q (K v)))
        (show Units.map (f v).toMonoidHom (Units.map σ.toMonoidHom z) =
          Units.map (u v).toMonoidHom (Units.map (f v).toMonoidHom z) from Units.ext (uf v z))
    rw [cm,←VariableSplitLocalization.signed_character_map q (i v) (fe v) (f v) (sq v)
      β hb (h v) (ne v) (sign v)]
    let hv := hr.map_of_injective (i v).injective
    apply VariableOrbitBadDivision.inside (i v r) hv (h v) (ne v) (W v) (lift v) (nz v)
      g (u v) (ub v) (by rw [←compat,sr,map_pow]) _ (A v) lt
    rw [←VariableSplitTameDouble.transport (i v r) hv (i v) (fe v) hr rfl,eq,root]
  refine VariableSplitWeightCriterion.excluded (q:=q) (g:=g) (P:=G) (C:=PowerClasses q E)
    (I:=I) (L:=fun v => PowerClasses q (K v)) {
    D := δ, X := X, «χ» := χ, σ := φ, loc := π, S := S, A := ∅, r := m, line := line
    gen := gen, tests := tests, tor := VariableKernel.classes_exponent
    divide := VariableKernel.divide r hr β hb cop
    weight := weight, missing := ?_, allowed := ?_, kernel := kernel
    second := ?_, endpoint := ?_ }
  · intro Q w hw eq
    have h0 : w=0 := by simpa using hw
    apply missing Q 0 (.inl rfl)
    rw [pow_zero,pow_one,eq,h0,pow_zero,pow_one]
  · exact fun n Q lt eq v hbad => (hbad (vanish n Q lt eq v)).elim
  · intro w hw n Q dvd gap eq hl hn
    apply block w hw Q hl hn
    intro j
    let v := sel w j
    have zero := vanish n Q (by omega) eq v
    rw [←VariableSplitLocalization.signed_character_map q (i v) (fe v) (f v) (sq v)
      β hb (h v) (ne v) (sign v)] at zero
    exact VariableOrbitBadDivision.double r hr g s sd sr (i v) (fe v) (h v) (ne v)
      (u v) (ub v) (compat v) (W v) (lift v) (nz v) Q (A v) gap
      (by rw [eq,fixed]) (by rw [eq,root]) zero
      (fun p => VariableOrbitBadResonance.distinct gen dvd (safe w hw j p))
  · intro Q eq trivial
    obtain ⟨v,hv⟩ := test
    let hi := hr.map_of_injective (i v).injective
    obtain ⟨a,ha⟩ := VariableOrbitBadDivision.endpoint (i v r) hi (h v) (ne v)
      (W v) (lift v) (nz v) (classMap q (i v) (fe v) Q) (A v) (m:=m)
      (by rw [←VariableSplitTameDouble.transport (i v r) hi (i v) (fe v) hr rfl,eq,root])
      (by rw [VariableSplitLocalization.signed_character_map q (i v) (fe v) (f v) (sq v)
                β hb (h v) (ne v) (sign v),trivial,map_one])
    exact hv a ha

#print axioms excluded

end
end Proofs.Beal.VariableOrbitBadDescent
