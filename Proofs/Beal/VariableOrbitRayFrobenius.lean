module

public import Proofs.Beal.VariableOrbitRayRamification
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Frobenius
import Mathlib.Tactic

/-! # Arithmetic Frobenius is the computed motion at a split prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayFrobenius
open NumberField IsDedekindDomain VariableAmbient VariableWitt VariableIntegral
open VariableOrbitRayResidue
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [hq : Fact q.Prime]
    {M : Type*} [Field M] [Finite M] [CharP M q]
    {E L : Type*} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
    (g : E →+* T q (ZMod q)) (f : L →+* T q M) (i : ZMod q →+* M)
    (sq : ∀ y, f (algebraMap E L y) = VariableOrbitWittInclude.ext q i (g y))
    {x : 𝓞 E} (hx : g (x:E) = ξ q (ZMod q))

include sq hx in
theorem inertia [IsGalois E L] :
    (prime f).asIdeal.inertia Gal(L/E) = ⊥ := by
  let _ := VariableOrbitRayCard.over_prime g f i sq
  let _ : IsGaloisGroup Gal(L/E) (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ E L
  apply (Subgroup.eq_bot_iff_card _).mpr
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G:=Gal(L/E)) (prime g).asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx (prime g).asIdeal (prime f).asIdeal Gal(L/E)]
  exact VariableOrbitRayRamification.index g f i sq hx

variable (τ : Gal(L/E)) (h : ℕ)
    (move : ∀ y, VariableOrbitWittInclude.ext q (frobenius M q) (f y)=f ((τ^h) y))

include sq move in
theorem arithmetic [IsGalois E L] : IsArithFrobAt (𝓞 E) (τ^h) (prime f).asIdeal := by
  let _ := VariableOrbitRayCard.over_prime g f i sq
  have c : Nat.card (𝓞 E ⧸ (prime f).asIdeal.under (𝓞 E)) = q := by
    rw [← Ideal.over_def (prime f).asIdeal (prime g).asIdeal]
    exact VariableOrbitRayCard.card g
  intro y
  rw [c,mem,map_sub,map_pow,sub_eq_zero]
  exact VariableOrbitRayCard.natural (frobenius M q)
    (a:=integer f y) (b:=integer f ((τ^h) • y)) (move (y:L)).symm

include sq hx move in
theorem eq [IsGalois E L] :
    arithFrobAt (S:=𝓞 L) (𝓞 E) Gal(L/E) (prime f).asIdeal = τ^h := by
  have act := arithmetic g f i sq τ h move
  have hm := (IsArithFrobAt.arithFrobAt (𝓞 E) Gal(L/E)
    (prime f).asIdeal).mul_inv_mem_inertia act
  rw [inertia g f i sq hx,Subgroup.mem_bot,mul_inv_eq_one] at hm
  exact hm

#print axioms inertia
#print axioms arithmetic
#print axioms eq

end
end Proofs.Beal.VariableOrbitRayFrobenius
