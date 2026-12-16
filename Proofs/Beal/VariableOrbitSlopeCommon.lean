module

public import Proofs.Beal.VariableOrbitSlopeTrace
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

/-! # A finite common-root test for the trace columns -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeCommon
open Finset Polynomial VariableOrbitSlopeTrace
open VariableOrbitSlopeChebyshev (U)
noncomputable section
set_option maxHeartbeats 1050000

def common (p q : ℕ) [Fact q.Prime] : (ZMod q)[X] := (active p q).gcd (fun i => column p q i)

def Test (p q : ℕ) [Fact q.Prime] : Prop :=
  ∀ x : ZMod q, (U ((q-1)/2)).eval x = 0 → ∃ i ∈ active p q, (column p q i).eval x ≠ 0

instance (p q : ℕ) [Fact q.Prime] : Decidable (Test p q) := by
  unfold Test
  infer_instance

variable {p q : ℕ} [hq : Fact q.Prime]
local notation "Q" => ZMod q

theorem roots (s : Finset ℕ) (x : Q) :
    (s.gcd (fun i => column p q i)).eval x = 0 ↔ ∀ i ∈ s, (column p q i).eval x=0 := by
  change IsRoot _ x ↔ ∀ i ∈ s, IsRoot _ x
  simp only [←dvd_iff_isRoot,Finset.dvd_gcd_iff]

theorem iff_common :
    Test p q ↔ ∀ x : Q, (U ((q-1)/2)).eval x=0 → (common p q).eval x ≠ 0 := by
  simp only [Test,common,ne_eq,roots,not_forall,exists_prop]

theorem subset {s : Finset ℕ} (hs : s ⊆ active p q)
    (ok : IsCoprime (U ((q-1)/2)) (s.gcd (fun i => column p q i))) : Test p q := by
  obtain ⟨A,B,e⟩ := ok
  intro x h
  by_contra! bad
  have eq := (roots (p:=p) s x).mpr (fun i hi => bad i (hs hi))
  have id := congrArg (Polynomial.eval x) e
  rw [eval_add,eval_mul,eval_mul,h,eq,mul_zero,mul_zero,zero_add,eval_one] at id
  exact zero_ne_one id

theorem coprime (ok : IsCoprime (U ((q-1)/2)) (common p q)) : Test p q :=
  subset (Subset.refl _) ok

#print axioms roots
#print axioms iff_common
#print axioms subset
#print axioms coprime

end
end Proofs.Beal.VariableOrbitSlopeCommon
