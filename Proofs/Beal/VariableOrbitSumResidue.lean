module

public import Proofs.Beal.VariableOrbitSumMotion
import Mathlib.Tactic

/-! # Residue tests for motions at the last division -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSumResidue
open NumberField VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableOrbitLastBlock (Blocked Solution)
open VariableOrbitLastPreimage (Restrict)
open VariableOrbitSumFrobenius
open VariableOrbitSumMotion (Data oriented value signal drift)
open VariableOrbitSumScore (Digit)
open VariableOrbitSumCoefficients (det)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} {I : Type*} {K : I → Type*} [∀ j, Field (K j)]
    {k E : Type*} [Field k] [Field E] [Algebra k E]
    {L : Type} [Field L] [NumberField L] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
    {β : E} {c : PowerClasses q E} {i : ∀ j, k →+* K j}

variable (D : Data L β c i) (φ : ∀ j, K j →+* K j) (h : I → ℕ)
    (move : ∀ j y, φ j (D.f j y)= D.f j ((D.τ^h j) y))

include move in
theorem fixed_value (j : I) : powerMap q (φ j) (value D j)=value D j := by
  rw [value,VariableOrbitSumMotion.transport D φ h move,
    Function.iterate_fixed (VariableOrbitSumMotion.fixed D)]

variable [∀ j, CharZero (K j)] (b : ∀ j, K j) (t a : ∀ j, PowerClasses q (K j))
    (nb : ∀ j, b j≠0)

omit [∀ j, CharZero (K j)] in
theorem fixed_offset (j : I) (ha : powerMap q (φ j) (a j)=a j) :
    drift φ (oriented D b a) j=1 := by
  classical
  rw [drift,increment,oriented]
  split
  · rw [ha,div_self']
  · rw [map_inv,ha,div_self']

variable [hq : Fact q.Prime]
include move nb

/-- A moving place with a nontrivial branch and fixed line data excludes
a solution by itself. The earlier phase always has fixed translation. -/
theorem single (j : I) (motion : ¬ q ∣ h j) (nz : value D j≠1)
    (ht : powerMap q (φ j) (t j)=t j) (ha : powerMap q (φ j) (a j)=a j) :
    Blocked q β i b t a c := by
  apply VariableOrbitSumMotion.blocked D φ h move b t a nb
  have nonzero : signal D h j≠1 := by
    intro e
    exact nz ((pow_eq_one_iff_of_coprime (hq.out.coprime_iff_not_dvd.mpr motion)).mp
      ⟨VariableKernel.classes_exponent _,e⟩)
  apply VariableOrbitSumFrobenius.single (i:=j) (VariableKernel.classes_exponent _) nonzero
    (fixed_offset D φ b a j ha)
  rw [drift,increment,ht,div_self']

omit [Fact q.Prime] in
/-- At a split place a moving translation alone can be contradictory. -/
theorem stationary (j : I) (still : h j=0) (ht : powerMap q (φ j) (t j)=t j)
    (ha : powerMap q (φ j) (a j)≠a j) : Blocked q β i b t a c := by
  classical
  apply VariableOrbitSumMotion.blocked D φ h move b t a nb
  rintro ⟨m,_,eq⟩
  obtain ⟨k',e⟩ := eq j
  change (value D j ^ h j)^m = drift φ (oriented D b a) j * drift φ t j ^ k' at e
  have one (n : ℤ) : (1:PowerClasses q (K j))^n=1 := one_zpow n
  have z : drift φ t j = 1 := by rw [drift,increment,ht,div_self']
  rw [still,pow_zero,one,z,one] at e
  have off : drift φ (oriented D b a) j = 1 := (mul_one _).symm.trans e.symm
  rw [drift,increment,oriented] at off
  split at off
  · exact ha (div_eq_one.mp off)
  · rw [map_inv] at off
    exact ha (inv_injective (div_eq_one.mp off))

/- The place map may repeat, so two independent residues at a single
place can also give the determinant test. -/
variable {V : Type*} (place : V → I) (ℓ : ∀ r, Digit q (PowerClasses q (K (place r))))

def branch (r : V) := (ℓ r).read (signal D h (place r))
def offset (r : V) := (ℓ r).read (drift φ (oriented D b a) (place r))

variable (kill : ∀ r, (ℓ r).read (drift φ t (place r))=0)

include kill in
theorem blocked (bad : ¬∃ u : ZMod q, u≠0 ∧ ∀ r,
    offset D φ b a place ℓ r = u * branch D h place ℓ r) : Blocked q β i b t a c := by
  apply VariableOrbitSumMotion.blocked D φ h move b t a nb
  rintro ⟨m,hm,eq⟩
  have selected : Compatible (F:=fun r => PowerClasses q (K (place r))) q
      (fun r => signal D h (place r)) (fun r => drift φ (oriented D b a) (place r))
      (fun r => drift φ t (place r)) :=
    ⟨m,hm,fun r => eq (place r)⟩
  exact bad (proportional selected ℓ kill)

include kill in
theorem rank_test (bad :
    (∃ r, ¬(branch D h place ℓ r=0 ↔ offset D φ b a place ℓ r=0)) ∨
    (∃ r s, det (branch D h place ℓ) (offset D φ b a place ℓ) r s ≠ 0)) :
    Blocked q β i b t a c :=
  blocked D φ h move b t a nb place ℓ kill ((rank _ _).mpr bad)

#print axioms fixed_value
#print axioms fixed_offset
#print axioms single
#print axioms stationary
#print axioms blocked
#print axioms rank_test

end
end Proofs.Beal.VariableOrbitSumResidue
