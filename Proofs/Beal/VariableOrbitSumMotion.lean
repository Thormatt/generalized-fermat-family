module

public import Proofs.Beal.VariableOrbitSumFrobenius
import Mathlib.Tactic

/-! # A last block by comparing the motions of local embeddings -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSumMotion
open NumberField VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableOrbitLastBlock (Blocked Solution)
open VariableOrbitLastPreimage (Restrict)
open VariableOrbitSumFrobenius
open VariableOrbitSymbolAction (act)
open VariableOrbitPairFields (iterate val_iterate)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} {I : Type*} {K : I → Type*} [∀ j, Field (K j)]
    {k E : Type*} [Field k] [Field E] [Algebra k E]
    {L : Type} [Field L] [NumberField L] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
    {β : E} {c : PowerClasses q E} {i : ∀ j, k →+* K j}

/-- Only the field data of a last block. The last block itself requires
a sign map, but the numerical obstruction does not use its action. -/
structure Data (L : Type) [Field L] [NumberField L] [Algebra E L] [Algebra k L]
    [IsScalarTower k E L] (β : E) (c : PowerClasses q E) (i : ∀ j, k →+* K j) where
  τ : Gal(L/E)
  J : L →+* L
  v : Lˣ
  f : ∀ j, L →+* K j
  degree : Module.finrank E L=q
  nt : τ≠1
  killed : powerMap q (algebraMap E L) c=1
  onBase : J.comp (algebraMap k L)=algebraMap k L
  neg : J (algebraMap E L β)= -algebraMap E L β
  branch : (v:L)=((2*algebraMap E L β)⁻¹)^2
  place : ∀ j, (f j).comp (algebraMap k L)=i j

variable (D : Data L β c i)

def value (j : I) := powerMap q (D.f j) (powerClass q D.v)

def signal (h : I → ℕ) (j : I) := value D j ^ h j

open scoped Classical in
def oriented (b : ∀ j, K j) (a : ∀ j, PowerClasses q (K j)) (j : I) :=
  if D.f j (algebraMap E L β)=b j then a j else (a j)⁻¹

def drift (φ : ∀ j, K j →+* K j) (a : ∀ j, PowerClasses q (K j)) (j : I) :=
  increment (powerMap q (φ j)) (a j)

variable (φ : ∀ j, K j →+* K j) (h : I → ℕ)
    (move : ∀ j y, φ j (D.f j y)= D.f j ((D.τ^h j) y))

theorem fixed : act q D.τ.toRingEquiv (powerClass q D.v)=powerClass q D.v := by
  apply congrArg (powerClass q)
  apply Units.ext
  change D.τ (D.v:L)=(D.v:L)
  rw [D.branch,map_pow,map_inv₀,map_mul,map_ofNat,D.τ.commutes]

include move in
theorem transport (j : I) (y : PowerClasses q L) :
    powerMap q (φ j) (powerMap q (D.f j) y)=
      powerMap q (D.f j) ((act q D.τ.toRingEquiv)^[h j] y) := by
  obtain ⟨u,rfl⟩ := VariableOrbitInflation.onto y
  rw [VariableOrbitPairFields.iterate]
  apply congrArg (powerClass q)
  apply Units.ext
  change φ j (D.f j (u:L))=D.f j _
  rw [move,AlgEquiv.coe_pow,val_iterate]
  rfl

variable [∀ j, CharZero (K j)] (b : ∀ j, K j) (t a : ∀ j, PowerClasses q (K j))

theorem signed (nb : ∀ j, b j≠0) {x : PowerClasses q L} (j : I)
    (res : Restrict q (b j) (algebraMap E L β) (t j) (a j) (D.f j) x) :
    ∃ r : ℤ, powerMap q (D.f j) x=oriented D b a j * t j ^ r := by
  classical
  rcases res with ⟨e,r,eq⟩ | ⟨e,r,eq⟩
  · exact ⟨r,by rw [oriented,ite_eq_left e,eq]⟩
  · have ne : D.f j (algebraMap E L β)≠b j := by
      rw [e]
      exact (VariableOrbitSumPaired.opposite (nb j)).symm
    exact ⟨r,by rw [oriented,ite_eq_right ne,eq]⟩

include move in
theorem necessary (nb : ∀ j, b j≠0) {P : PowerClasses q L → Prop}
    (sol : Solution q D.τ.toRingEquiv.toRingHom (powerClass q D.v)
      D.f b (algebraMap E L β) t a P) :
    Compatible (F:=fun j => PowerClasses q (K j)) q (signal D h)
      (drift φ (oriented D b a)) (drift φ t) := by
  obtain ⟨x,m,hm,eq,_,res⟩ := sol
  refine ⟨m,hm,fun j => ?_⟩
  exact motion (G:=PowerClasses q L) (H:=PowerClasses q (K j)) (x:=x) (d:=powerClass q D.v)
    (m:=m) (a:=oriented D b a j) (t:=t j) (act q D.τ.toRingEquiv) (fixed D) eq
    (powerMap q (φ j)) (powerMap q (D.f j)) (h j) (transport D φ h move j)
    (signed D b t a nb j (res j))

include move in
theorem blocked (nb : ∀ j, b j≠0)
    (bad : ¬ Compatible (F:=fun j => PowerClasses q (K j)) q (signal D h)
      (drift φ (oriented D b a)) (drift φ t)) : Blocked q β i b t a c :=
  ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    D.τ,D.J,D.v,D.f,D.degree,D.nt,D.killed,D.onBase,D.neg,D.branch,D.place,
    fun sol => bad (necessary D φ h move b t a nb sol)⟩

#print axioms fixed
#print axioms transport
#print axioms signed
#print axioms necessary
#print axioms blocked

end
end Proofs.Beal.VariableOrbitSumMotion
