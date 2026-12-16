module

public import Proofs.Beal.VariableOrbitQuotientTransfer
public import Proofs.Beal.VariableOrbitLineBlock
import Mathlib.Tactic

/-! # Project the last torsion line only at resonant places -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitQuotientLine
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization
open VariableOrbitLinePreimage (Restrict)
open VariableOrbitQuotientTransfer (reduce)
open VariableOrbitSymbolAction (act)
open VariableOrbitInflation (onto)
open VariableSplitTameLine (OnLine)

variable {q g w l : ℕ} {L K : Type*} [Field L] [Field K]
  (f : L →+* K) (ρ : L ≃+* L) (B : Subgroup (PowerClasses q K))
  {x d : PowerClasses q L} {t : PowerClasses q K}

theorem iterated (i : ℕ) (y : PowerClasses q L) :
    powerMap q f ((act q ρ)^[i] y)=powerMap q (f.comp (ρ^i).toRingHom) y := by
  induction i generalizing y with
  | zero =>
    obtain ⟨v,rfl⟩ := onto y
    rw [pow_zero]
    rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply,ih,pow_succ]
    obtain ⟨v,rfl⟩ := onto y
    rfl

theorem line {T : Type*} [CommGroup T] (π : PowerClasses q K →* T)
    (kill : ∀ y ∈ B, π y=1) (i : ℕ)
    (res : (0<l ∧ (g:ZMod q)^(w+l)=g) → t ∈ B)
    (h : Restrict q g w l t (f.comp (ρ^i).toRingHom) x d) :
    ∃ k : ℤ, π (powerMap q f ((act q ρ)^[i] x)) =
      π (powerMap q f ((act q ρ)^[i] d))^k := by
  simp only [iterated]
  unfold Restrict at h
  split at h
  next a =>
    obtain ⟨j,hj⟩ := h
    refine ⟨0,?_⟩
    rw [hj,zpow_zero]
    exact kill _ (B.zpow_mem (res a) j)
  next =>
    obtain ⟨j,hj⟩ := h
    exact ⟨j,by rw [hj,map_zpow]⟩

theorem preserved {S : L ≃+* L} {σ : K →+* K} (lift : ∀ z, f (S z)=σ (f z))
    (st : ∀ v ∈ B, powerMap q σ v ∈ B)
    (v : PowerClasses q L) (h : powerMap q f v ∈ B) :
    powerMap q f (act q S v) ∈ B := by
  obtain ⟨u,rfl⟩ := onto v
  have e : powerMap q f (act q S (VariableExclusion.powerClass q u)) =
      powerMap q σ (powerMap q f (VariableExclusion.powerClass q u)) :=
    congrArg (VariableExclusion.powerClass q) (Units.ext (lift (u:L)))
  rw [e]
  exact st _ h

#print axioms line
#print axioms preserved

end
end Proofs.Beal.VariableOrbitQuotientLine
