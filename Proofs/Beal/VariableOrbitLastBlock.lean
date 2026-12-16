module

public import Proofs.Beal.VariableOrbitLastPreimage
public import Proofs.Beal.VariableSplitTameArithmetic
import Mathlib.Tactic

/-! # One arithmetic block for both phases of weight one

The translation parameter can be one at earlier depths. At the last
depth the sign is forced by the image of the chosen branch. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLastBlock
open NumberField VariableCover VariableLocalization VariableSplitPreimageDefect
open VariableSplitTameSign VariableOrbitLastPreimage
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {k E : Type*} [Field k] [Field E] [Algebra k E]
    {I : Type*} {K : I → Type*} [∀ v, Field (K v)]

def Solution (q : ℕ) {L : Type*} [Field L] (τ : L →+* L) (η : PowerClasses q L)
    (f : ∀ v, L →+* K v) (b : ∀ v, K v) (c : L) (t a : ∀ v, PowerClasses q (K v))
    (Aux : PowerClasses q L → Prop) : Prop :=
  ∃ x : PowerClasses q L, ∃ n : ℤ, ¬ (q:ℤ) ∣ n ∧
    powerMap q τ x / x=η^n ∧ Aux x ∧ ∀ j, Restrict q (b j) c (t j) (a j) (f j) x

def Blocked (q : ℕ) (β : E) (i : ∀ v, k →+* K v) (b : ∀ v, K v)
    (t a : ∀ v, PowerClasses q (K v)) (c : PowerClasses q E) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L) (_ : Algebra k L)
      (_ : IsScalarTower k E L) (τ : Gal(L/E)) (J : L →+* L) (v : Lˣ) (f : ∀ z, L →+* K z),
    Module.finrank E L=q ∧ τ ≠ 1 ∧ powerMap q (algebraMap E L) c=1 ∧
    J.comp (algebraMap k L)=algebraMap k L ∧ J (algebraMap E L β) = -algebraMap E L β ∧
    (v:L) = ((2*algebraMap E L β)⁻¹)^2 ∧ (∀ z, (f z).comp (algebraMap k L)=i z) ∧
    ¬ Solution q τ.toRingEquiv.toRingHom (QuotientGroup.mk' (powers q L) v)
      f b (algebraMap E L β) t a
      (Good q (algebraMap E L β) J (QuotientGroup.mk' (powers q L) v))

variable {q : ℕ} {β : E} {t z : ∀ a, PowerClasses q (K a)}
variable [Fact q.Prime] [Fact (Odd q)]
    {d : k} [Fact (Irreducible (branchPoly d))] [IsDedekindDomain (Cover q d)]
    (hb : β^2=algebraMap k E d) (ne : β≠0) (r : k) (hr : IsPrimitiveRoot r q)
    [∀ v, CharZero (K v)] (i : ∀ v, k →+* K v) {e b : ∀ v, K v}
    [∀ v, IsDedekindDomain (Cover q (e v))] (fe : ∀ v, i v d=e v)
    (h : ∀ v, b v ^ 2=e v) (nb : ∀ v, b v≠0)

include ne in
theorem block {c : PowerClasses q E} (test : Blocked q β i b t z c)
    (P : ClassGroup (Cover q d)) (a : ℕ) (eq : signedCharacter q β hb P = c^a)
    (nz : signedCharacter q β hb P≠1)
    (localTest : ∀ j, Ready r hr (i j) (fe j) (h j) (nb j) (t j) (z j) P) : False := by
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
    exact VariableOrbitLastPreimage.image r hr (i j) (fe j) (h j) (nb j)
      (algebraMap k L) rfl (f j) (sq j) (square hb L) nβ P Q pre (localTest j)

#print axioms block

end
end Proofs.Beal.VariableOrbitLastBlock
