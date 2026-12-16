module

public import Proofs.Beal.VariableOrbitMotionField
import Mathlib.Tactic

/-! # Nonzero motion exactly for nonsplit base classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionDescent
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization
variable {q : ℕ} [hq : Fact q.Prime]
    {E L K : Type*} [Field E] [Field L] [Field K] [Algebra E L]
    {ζ u : E} {x : L} (τ : Gal(L/E)) (f : L →+* K) (Φ : K →+* K)
local notation "e" => algebraMap E L
open VariableExclusion (powerClass)
open VariableDetection (trivial_iff)
open VariableOrbitInflation (onto)

variable {F : Type*} [Field F] (ι : F →+* K) (g : E →+* F) {c : PowerClasses q E}
    (fixed : ∀ a, Φ (ι a)=ι a)
    (desc : ∀ a, Φ a=a → ∃ b, ι b=a)
    (sq : ∀ u, f (algebraMap E L u)=ι (g u))

theorem test (u : Eˣ) {A : Type*} [Field A] (j : E →+* A) :
    powerMap q j (powerClass q u)=1 ↔ ∃ y : A, j (u:E)=y^q :=
  trivial_iff q (Units.map j.toMonoidHom u)

include fixed desc sq in
theorem local_root (hz : IsPrimitiveRoot ζ q) (v : Eˣ) (root : x^q=e (v:E)) (nx : x≠0) :
    Φ (f x)=f x ↔ powerMap q g (powerClass q v)=1 := by
  rw [test]
  constructor
  · intro eq
    obtain ⟨y,hy⟩ := desc _ eq
    refine ⟨y,ι.injective ?_⟩
    rw [map_pow,hy,←map_pow,root,sq]
  rintro ⟨y,hy⟩
  have p : (ι y/f x)^q=1 := by
    rw [div_pow,←map_pow,←map_pow,root,←hy,sq,div_self]
    exact (map_ne_zero _).mpr ((map_ne_zero _).mpr v.ne_zero)
  obtain ⟨i,_,r⟩ := ((hz.map_of_injective g.injective).map_of_injective ι.injective).eq_pow_of_pow_eq_one p
  have h := (eq_div_iff ((map_ne_zero f).mpr nx)).mp r
  apply mul_left_cancel₀ (pow_ne_zero i ((map_ne_zero _).mpr
    ((map_ne_zero _).mpr (hz.ne_zero (NeZero.ne q)))) : (ι (g ζ))^i ≠ 0)
  have eq := congrArg Φ h
  rw [map_mul,map_pow,fixed,fixed] at eq
  exact eq.trans h.symm

include fixed desc sq in
theorem motion (deg : Module.finrank E L=q) (nt : τ ≠ 1)
    (hz : IsPrimitiveRoot ζ q) (kill : powerMap q e c=1) (live : c≠1) :
    ∃ i : ℕ, i<q ∧ (∀ y, Φ (f y)=f ((τ^i) y)) ∧ (i=0 ↔ powerMap q g c=1) := by
  obtain ⟨v,rfl⟩ := onto c
  obtain ⟨z,hz'⟩ := (test v e).mp kill
  have nz : z≠0 := by
    intro zero
    rw [zero,zero_pow (NeZero.ne q)] at hz'
    exact (map_ne_zero _).mpr v.ne_zero hz'
  have moved : τ z ≠ z := by
    intro same
    obtain ⟨a,ha⟩ := VariableSplitTameCyclic.descent deg τ nt z same
    apply live
    apply (trivial_iff q v).mpr
    exact ⟨a,(algebraMap E L).injective (by rw [map_pow,ha,hz'])⟩
  obtain ⟨i,hi,act,eq⟩ := VariableOrbitMotionField.motion τ f Φ deg hz hz'.symm nz moved
    (fun u => by rw [sq,fixed])
  exact ⟨i,hi,act,eq.trans (local_root f Φ ι g fixed desc sq hz v hz'.symm nz)⟩

#print axioms local_root
#print axioms motion

end
end Proofs.Beal.VariableOrbitMotionDescent
