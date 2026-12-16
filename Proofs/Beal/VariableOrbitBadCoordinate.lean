module

public import Proofs.Beal.VariableOrbitBadCriterion
import Mathlib.Tactic

/-! # Local exponents and the ordinary nonzero-shift criterion

The tame scalar at a last nonzero torsion character of height ℓ is the
inverse of g^ℓ modulo q. The obstruction to a second division is equality
of this scalar with the weight w−1 scalar. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBadCoordinate
open VariableCover VariableLocalization VariableSplitStable
open VariableSplitTameCriterion VariableSplitTameArithmetic VariableOrbitBadDescent
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

section Coordinates
variable {q g : ℕ} {I C : Type*} [CommGroup C] {ℓ b : I → ℕ}
    {P : ℕ → Type*} {S : Finset ℕ} {sel : ∀ w, P w → I}

theorem inverse {a c : ℕ} {x y : C} (tx : x^q=1) (ty : y^q=1)
    (inv : (g:ZMod q)^a*c=1) : y^(g^a:ℕ)=x ↔ y=x^c := by
  have e : (g^a:ℕ)*c ≡ 1 [MOD q] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,inv]
  constructor
  · intro h
    rw [←h,←pow_mul,pow_eq_pow_of_modEq e ty,pow_one]
  · intro h
    rw [h,←pow_mul,Nat.mul_comm,pow_eq_pow_of_modEq e tx,pow_one]

theorem missing_iff (inv : ∀ i, (g:ZMod q)^(ℓ i)*b i=1)
    (σ : C →* C) (x : C) (tx : x^q=1) :
    Missing g ℓ σ x ↔ (σ x=x → x=1) ∧ ∀ i, σ x=x^(b i) → x=1 := by
  have ty : σ x^q=1 := by rw [←map_pow,tx,map_one]
  constructor
  · intro h
    exact ⟨fun e => h 0 (.inl rfl) (by rw [pow_zero,pow_one,e]),
      fun i e => h (ℓ i) (.inr ⟨i,rfl⟩) ((inverse tx ty (inv i)).mpr e)⟩
  · rintro ⟨fix,weights⟩ a (rfl|⟨i,rfl⟩) e
    · exact fix (by simpa only [pow_zero,pow_one] using e)
    · exact weights i ((inverse tx ty (inv i)).mp e)

theorem different {w a c : ℕ} (pos : 0 < w) (inv : (g:ZMod q)^a*c=1)
    (unit : IsUnit (g:ZMod q)) :
    (g:ZMod q)^(w+a) ≠ g ↔ (g:ZMod q)^(w-1) ≠ c := by
  have eq : (g:ZMod q)^(w+a)=(g:ZMod q)*((g:ZMod q)^(w-1)*(g:ZMod q)^a) := by
    rw [pow_add,←mul_assoc,←pow_succ',Nat.sub_add_cancel pos]
  apply not_congr
  rw [eq]
  constructor
  · intro h
    have v : (g:ZMod q)^(w-1)*(g:ZMod q)^a=1 := unit.mul_left_cancel (h.trans (mul_one _).symm)
    calc
      (g:ZMod q)^(w-1) = (g:ZMod q)^(w-1)*((g:ZMod q)^a*c) := by rw [inv,mul_one]
      _ = c := by rw [←mul_assoc,v,one_mul]
  · intro h
    rw [h,mul_comm (c:ZMod q),inv,mul_one]

theorem safe_iff (unit : IsUnit (g:ZMod q))
    (inv : ∀ i, (g:ZMod q)^(ℓ i)*b i=1) (pos : ∀ w ∈ S, 0 < w) :
    Safe q g S ℓ sel ↔
      ∀ w ∈ S, ∀ j : P w, 0 < ℓ (sel w j) → (g:ZMod q)^(w-1) ≠ b (sel w j) :=
  ⟨fun h w hw j hpos => (different (pos w hw) (inv _) unit).mp (h w hw j hpos),
   fun h w hw j hpos => (different (pos w hw) (inv _) unit).mpr (h w hw j hpos)⟩

theorem safe_zero (q g : ℕ) (S : Finset ℕ) (sel : ∀ w, P w → I) :
    Safe q g S (fun _ => 0) sel := fun _ _ _ p => (Nat.lt_irrefl 0 p).elim

theorem missing_zero (I : Type*) (g : ℕ) (σ : C →* C) (x : C) :
    Missing g (fun _ : I => 0) σ x ↔ (σ x=x → x=1) := by
  constructor
  · exact fun h e => h 0 (.inl rfl) (by rw [pow_zero,pow_one,e])
  · rintro h a (rfl|⟨_,rfl⟩) e <;> apply h <;> simpa only [pow_zero,pow_one] using e

end Coordinates

section Ordinary
variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E] [NumberField E] {d : k}
  [IsDedekindDomain (Cover q d)] [Fact (Irreducible (branchPoly d))]
  (r : k) (hr : IsPrimitiveRoot r q) (β : E) (hb : β^2=algebraMap k E d)
  (σ : E →+* E) (X : ClassGroup (Cover q d)) (m : ℕ)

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

variable (A : ∀ v, ClassGroup (Cover q (e v)))
    (root : ∀ v, classMap q (i v) (fe v) X=A v^(q^m:ℕ))
    (nz : ∀ v, VariableSplitSigned.signedCharacter q (h v) (ne v) (generator q (b v) (h v))≠1)
    (test : ∃ v, ∀ a : ℤ, VariableSplitSigned.signedCharacter q (h v) (ne v) (A v) ≠
      (VariableSplitSigned.signedCharacter q (h v) (ne v) (generator q (b v) (h v)))^a)
    (S : Finset ℕ) (tests : VariableSplitWeights.Tests q S)
    (nb : β≠0) (j : E →+* E) (ji : j.comp (algebraMap k E)=algebraMap k E)
    (jb : j β= -β)
    (missing : ∀ x, Admissible q β j x → powerMap q σ x=x → x=1)
    (basis : ℕ → PowerClasses q E)
    (eig : ∀ w ∈ S, powerMap q σ (basis w) = basis w ^ (g^w:ℕ))
    (kernel : ∀ x, Admissible q β j x → (∀ v, powerMap q (f v) x=1) →
      ∃ a : ℕ → ℕ, x=∏ w ∈ S, basis w ^ a w)
    (block : ∀ w ∈ S, Blocked q β i (basis w))

include hr hb nb cop gen sr ext sb fixed sq sign ub uf root nz test tests ji jb missing eig kernel block in
/-- Recover the original hypotheses with the generator itself as the
last witness at every place and with every place selected. -/
theorem ordinary : False := by
  refine VariableOrbitBadCriterion.excluded (P:=fun _ => I) r hr β hb σ X m cop g gen
    s sd sr ext sb fixed e b i fe f sq h ne sign u ub uf A root (fun _ => 0)
    (fun v => generator q (b v) (h v)) (fun _ => rfl) nz test S tests (fun _ => id)
    (safe_zero q g S _) nb j ji jb ?_ basis eig kernel block
  exact fun x hx => (missing_zero (C:=PowerClasses q E) I g (powerMap q σ) x).mpr (missing x hx)

end Ordinary

#print axioms missing_iff
#print axioms safe_iff
#print axioms ordinary

end
end Proofs.Beal.VariableOrbitBadCoordinate
