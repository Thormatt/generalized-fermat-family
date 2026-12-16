module

public import Proofs.Beal.VariableOrbitRankRationalImage
public import Proofs.Beal.VariableOrbitRankEndpoint
public import Proofs.Beal.VariableOrbitProjectComplete
import Mathlib.Tactic

/-! # Four rational diagonal readings force at least three dimensions

The local projection can be chosen freely. All four roots must occur
at a common depth and come from global classes in the same source. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRationalLower
noncomputable section

open VariableCover (PowerClasses)
open VariableOrbitRankLeading (Reads)
open VariableOrbitRankDifference (gap)
open VariableOrbitRankRational (value labels)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRankFiltration (F W)
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

variable {p q m : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
    {G L C H : Type*} [CommGroup G] [CommGroup L] [CommGroup C] [CommGroup H]
    (loc : G →* L) (redG : G →* C) (ψ : L →* H) [Finite (F q loc redG 1)]
    (inj : Function.Injective (fun y : L => y^q))
    (divide : ∀ x, redG x=1 → ∃ z, x=z^q)
    (glob : ∀ x, ψ (loc x)=1) (exp : ∀ y, ψ y ^ q=1)
    {K : Type*} [Field K] [CharP K q] [Algebra (ZMod q) K] {w c : K}
include inj divide glob exp

theorem lower {R k : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
    [Field k] [Algebra R k] [IsFractionRing R k]
    (r : H →* PowerClasses q k) {red : R →+* K} {π : R}
    (ker : ∀ x, red x=0 ↔ π ∣ x) (ram : π^(q-1) ∣ (q:R)) (nz : π≠0)
    (nc : c≠0) (hw : IsPrimitiveRoot w p) (big : 32 < p) (ne : p ≠ q)
    (large : 2 < q) {l : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) l)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p) = p-1)
    (roots : ∀ j, ∃ x y, loc x=y^(q^m) ∧
      Reads q red π (r (ψ y)) (gap q c (value w (labels p j)))) :
    q^3 ≤ Nat.card (F q loc redG 1) := by
  let _ := VariableOrbitRankEndpoint.finite loc redG ψ inj divide glob exp m
  refine le_trans ?_ (VariableOrbitRankEndpoint.card loc redG ψ inj divide glob exp m)
  apply VariableOrbitRankRationalImage.card (r.comp (W q loc ψ m).subtype)
    ker ram nz nc hw big ne large base degree size
  intro j
  obtain ⟨x,y,e,h⟩ := roots j
  exact ⟨⟨ψ y,x,y,rfl,e⟩,h⟩

open VariableAmbient VariableIntegral VariableOrbitProjectOrder VariableOrbitProjectComplete
open VariableOrbitProjectResidue (red ker)

theorem witt [Finite K]
    (r : H →* PowerClasses q (T q K))
    (nc : c≠0) (hw : IsPrimitiveRoot w p) (big : 32 < p) (ne : p ≠ q)
    (large : 2 < q) {l : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) l)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p) = p-1)
    (roots : ∀ j, ∃ x y, loc x=y^(q^m) ∧
      Reads q (red q K) (1-xiOrder q K) (r (ψ y)) (gap q c (value w (labels p j)))) :
    q^3 ≤ Nat.card (F q loc redG 1) :=
  lower loc redG ψ inj divide glob exp r (ker q K) (ramified q K)
    (sub_ne_zero.mpr ((primitive q K).ne_one hq.out.one_lt).symm) nc hw big ne large base
    degree size roots

#print axioms lower
#print axioms witt

end
end Proofs.Beal.VariableOrbitRankRationalLower
