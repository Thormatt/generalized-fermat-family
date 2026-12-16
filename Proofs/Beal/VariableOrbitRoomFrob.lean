module

public import Proofs.Beal.VariableOrbitRoomKernel
public import Proofs.Beal.VariableOrbitProjectEmbeddings
import Mathlib.Tactic

/-! # Residue Frobenius on single local power classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomFrob
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableAmbient
open VariableOrbitProjectEmbeddings (ψ)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitWittInclude (ext)
open VariableOrbitRoomKernel (baseMap)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

private theorem composed {A B C : Type} [Field A] [Field B] [Field C]
    (q : ℕ) (u : B →+* C) (v : A →+* B) :
    powerMap q (u.comp v) = (powerMap q u).comp (powerMap q v) := by
  ext
  rfl

theorem periodic {A : Type} [Field A] (q : ℕ) {d : ℕ} (f : A →+* A)
    (fixed : ∀ a, f^[d] a=a) (c : PowerClasses q A) :
    (powerMap q f)^[d] c = c := by
  have iterate (n : ℕ) : (powerMap q f)^[n] c = powerMap q (f^n) c := by
    induction n with
    | zero =>
      rw [Function.iterate_zero_apply,pow_zero]
      obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective _ c
      rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ']
      exact DFunLike.congr_fun (composed q f (f^n)).symm c
  have e : f^d = 1 := RingHom.ext (fun x => fixed x)
  rw [iterate,e]
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective _ c
  rfl

def lift (q : ℕ) [Fact q.Prime] (K : Type) [Field K] [Finite K] [CharP K q] :=
  powerMap q (ext q (frobenius K q))

variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
    {K : Type} [Field K] [Finite K] [CharP K q] {w : K} (hw : IsPrimitiveRoot w p)

theorem component (d : (ZMod p)ˣ) (c : PowerClasses q E) :
    baseMap E h hw (powerMap q (ψ E h) c) d = lift q K (baseMap E h hw c d) := by
  have eq : (small E h hw d).comp (ψ E h) =
      (ext q (frobenius K q)).comp (small E h hw d) :=
    RingHom.ext (VariableOrbitProjectEmbeddings.semiconj E h hw d)
  have e := congrArg (fun f => powerMap q f) eq
  rw [composed,composed] at e
  exact DFunLike.congr_fun e c

theorem cycle [Algebra (ZMod q) K] (c : PowerClasses q (T q K)) :
    (lift q K)^[Module.finrank (ZMod q) K] c = c :=
  periodic q _ (VariableOrbitProjectWittFrob.period q K) c

#print axioms periodic
#print axioms component
#print axioms cycle

end
end Proofs.Beal.VariableOrbitRoomFrob
