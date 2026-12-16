module

public import Proofs.Beal.VariableOrbitCompositeCertificate
import Mathlib.Tactic

/-! # The projected Jacobi test for torsion classes and their dual characters -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeEven
open Finset NumberField VariableClassAction
open VariableOrbitCompositeMixed (lower)
open VariableOrbitCompositeProjection (pair)
open VariableOrbitCompositeCertificate (Certificate vanish)
open VariableOrbitRaySlopeCharacter (aut)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p*q} ℚ K] {z : K}
    {a t : ℕ} {L : ℕ → ℕ} {g : (ZMod q)ˣ}
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "W" => (ZMod (p*q))ˣ
local notation "Cl" => ClassGroup (𝓞 K)

theorem translated (h : p≠q) (large : 2<p) (hz : IsPrimitiveRoot z (p*q))
    (C : Cl) (b : U) :
    ∏ i ∈ lower (pair h (1,-1)), action K (aut K (pair h (b,1)*i⁻¹)) C=1 :=
  VariableOrbitCompositeGlobal.translated K hz
    (large.trans_le (Nat.le_mul_of_pos_right p hq.out.pos))
    C _ (VariableOrbitCompositeProjection.nontrivial h large) _

theorem classes (h : p≠q) (large : 2<p) (odd : Odd q) (hz : IsPrimitiveRoot z (p*q))
    (hg : IsPrimitiveRoot (g:Q) (q-1)) (ha : (a:Q)=(g:Q)^t) (test : Certificate h t L)
    (C : Cl) (kill : C^q=1)
    (sign : action K (aut K (pair h (-1,1))) C=C⁻¹)
    (eig : action K (aut K (pair h (1,g))) C=C^a) : C=1 := by
  let f (j : W) := action K (aut K j) C
  have f1 : f 1=C := by simp [f]
  have tors (j : W) : f j^q=1 := by rw [show f j=_ from rfl,←map_pow,kill,map_one]
  have neg : f (pair h (-1,1))=(f 1)⁻¹ := by rw [f1];exact sign
  have step (j : W) : f (j*pair h (1,g))=f j^a := by
    unfold f
    rw [map_mul,map_mul,MulAut.mul_apply,eig,map_pow]
  exact f1.symm.trans (vanish h odd hg ha test f tors neg step (translated h large hz C))

theorem dual {G : Type*} [CommGroup G]
    (h : p≠q) (large : 2<p) (odd : Odd q) (hz : IsPrimitiveRoot z (p*q))
    (hg : IsPrimitiveRoot (g:Q) (q-1)) (ha : (a:Q)=(g:Q)^t) (test : Certificate h t L)
    (χ : Cl →* G) (kill : ∀ D, (χ D)^q=1)
    (sign : ∀ D, χ (action K (aut K (pair h (-1,1))) D)=(χ D)⁻¹)
    (eig : ∀ D, χ (action K (aut K (pair h (1,g))) D)=(χ D)^a)
    (C : Cl) : χ C=1 := by
  let f (j : W) := χ (action K (aut K j) C)
  have f1 : f 1=χ C := by simp [f]
  have tors (j : W) : f j^q=1 := kill _
  have neg : f (pair h (-1,1))=(f 1)⁻¹ := by rw [f1];exact sign C
  have step (j : W) : f (j*pair h (1,g))=f j^a := by
    unfold f
    rw [mul_comm j,map_mul,map_mul,MulAut.mul_apply,eig]
  have rel (b : U) : ∏ i ∈ lower (pair h (1,-1)), f (pair h (b,1)*i⁻¹)=1 := by
    unfold f
    rw [←map_prod,translated h large hz,map_one]
  exact f1.symm.trans (vanish h odd hg ha test f tors neg step rel)

#print axioms translated
#print axioms classes
#print axioms dual
end
end Proofs.Beal.VariableOrbitCompositeEven
