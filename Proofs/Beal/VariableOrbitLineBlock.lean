module

public import Proofs.Beal.VariableOrbitLinePreimage
public import Proofs.Beal.VariableSplitTameArithmetic
import Mathlib.Tactic

/-! # A second obstruction allowing the resonant torsion line

At a resonant place of positive local depth the last torsion line
replaces the ordinary branch line. No support or sign test changes. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLineBlock
open NumberField VariableCover VariableLocalization VariableSplitPreimageDefect
open VariableSplitTameSign VariableOrbitLinePreimage
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {k E : Type*} [Field k] [Field E] [Algebra k E]
    {I : Type*} {K : I → Type*} [∀ v, Field (K v)]

def Solution (q g w : ℕ) {L : Type*} [Field L] (τ : L →+* L) (η : PowerClasses q L)
    (f : ∀ a, L →+* K a) (ℓ : I → ℕ) (t : ∀ a, PowerClasses q (K a))
    (Aux : PowerClasses q L → Prop) : Prop :=
  ∃ x : PowerClasses q L, ∃ n : ℤ, ¬ (q:ℤ) ∣ n ∧
    powerMap q τ x / x=η^n ∧ Aux x ∧ ∀ a, Restrict q g w (ℓ a) (t a) (f a) x η

def Blocked (q g w : ℕ) (β : E) (i : ∀ v, k →+* K v)
    (ℓ : I → ℕ) (t : ∀ a, PowerClasses q (K a)) (c : PowerClasses q E) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L) (_ : Algebra k L)
      (_ : IsScalarTower k E L) (τ : Gal(L/E)) (J : L →+* L) (v : Lˣ) (f : ∀ a, L →+* K a),
    Module.finrank E L=q ∧ τ ≠ 1 ∧ powerMap q (algebraMap E L) c=1 ∧
    J.comp (algebraMap k L)=algebraMap k L ∧ J (algebraMap E L β) = -algebraMap E L β ∧
    (v:L) = ((2*algebraMap E L β)⁻¹)^2 ∧ (∀ a, (f a).comp (algebraMap k L)=i a) ∧
    ¬ Solution q g w τ.toRingEquiv.toRingHom (QuotientGroup.mk' (powers q L) v) f ℓ t
      (Good q (algebraMap E L β) J (QuotientGroup.mk' (powers q L) v))

variable {q g w : ℕ} {β : E} {ℓ : I → ℕ} {t : ∀ a, PowerClasses q (K a)}

theorem ordinary {i : ∀ v, k →+* K v} {c : PowerClasses q E}
    (safe : ∀ j, 0 < ℓ j → (g:ZMod q)^(w+ℓ j) ≠ g)
    (old : VariableSplitTameArithmetic.Blocked q β i c) : Blocked q g w β i ℓ t c := by
  obtain ⟨L,fl,nl,ae,ak,tow,τ,J,v,f,deg,nt,kill,ji,jb,hv,sq,forbidden⟩ := old
  refine ⟨L,fl,nl,ae,ak,tow,τ,J,v,f,deg,nt,kill,ji,jb,hv,sq,?_⟩
  rintro ⟨x,n,hn,e,aux,h⟩
  refine forbidden ⟨x,n,hn,e,aux,fun j => ?_⟩
  have h' := h j
  rw [Restrict,ite_eq_right (fun p => safe j p.1 p.2)] at h'
  exact h'

variable [Fact q.Prime] [Fact (Odd q)]
    {d : k} [Fact (Irreducible (branchPoly d))] [IsDedekindDomain (Cover q d)]
    (hb : β^2=algebraMap k E d) (ne : β≠0) (r : k) (hr : IsPrimitiveRoot r q)
    [∀ v, CharZero (K v)] (i : ∀ v, k →+* K v) {e b : ∀ v, K v}
    [∀ v, IsDedekindDomain (Cover q (e v))] (fe : ∀ v, i v d=e v)
    (h : ∀ v, b v ^ 2=e v) (nb : ∀ v, b v≠0)

include ne in
theorem block {c : PowerClasses q E} (test : Blocked q g w β i ℓ t c)
    (P : ClassGroup (Cover q d)) (a : ℕ) (eq : signedCharacter q β hb P = c^a)
    (nz : signedCharacter q β hb P≠1)
    (localTest : ∀ j, Ready r hr (i j) (fe j) (h j) (nb j) g w (ℓ j) (t j) P) : False := by
  obtain ⟨L,fl,nl,ae,ak,tow,τ,J,v,f,deg,nt,kill,ji,jb,hv,sq,forbidden⟩ := test
  have nβ : algebraMap E L β≠0 := (_root_.map_ne_zero _).mpr ne
  have hd : algebraMap k L d≠0 := by rw [←square hb L];exact pow_ne_zero _ nβ
  let _ := cover_dedekind q hd
  have dies : powerMap q (algebraMap E L) (signedCharacter q β hb P)=1 := by
    rw [eq,map_pow,kill,one_pow]
  have tr : τ (algebraMap k L r)=algebraMap k L r := by
    rw [IsScalarTower.algebraMap_apply k E L,τ.commutes]
  have hr' := hr.map_of_injective (algebraMap k L).injective
  obtain ⟨Q,pre,n,hn,_,rel⟩ :=
    defect hb τ.toRingEquiv.toRingHom τ.commutes ne (algebraMap k L r) hr' tr
      (VariableSplitTameCyclic.descent deg τ nt) v hv P nz dies
  refine forbidden ⟨_,n,hn,rel,?_,?_⟩
  · exact VariableSplitTameSign.good (algebraMap k L) rfl (square hb L) nβ r hr J ji jb v hv P Q pre
  · intro j
    exact VariableOrbitLinePreimage.image r hr (i j) (fe j) (h j) (nb j)
      (algebraMap k L) rfl (f j) (sq j) (square hb L) nβ v hv P Q pre (localTest j)

#print axioms ordinary
#print axioms block

end
end Proofs.Beal.VariableOrbitLineBlock
