module

public import Proofs.Beal.VariableOrbitMassCorank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # A single entry perturbation and divisibility by a prime square -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMPerturb
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [hq : Fact q.Prime] (X : Matrix ι ι ℤ)

theorem corank (dv : (q:ℤ) ∣ X.det) (nd : ¬(q:ℤ)^2 ∣ X.det) :
    ((Int.castRingHom (ZMod q)).mapMatrix X).rank + 1 = Fintype.card ι := by
  let A := (Int.castRingHom (ZMod q)).mapMatrix X
  have zero : A.det = 0 := by
    unfold A
    rw [← RingHom.map_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv
  have ne : A.rank ≠ Fintype.card ι := by
    intro eq
    have h := (isUnit_iff_isUnit_det A).mp
      (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr eq))
    exact h.ne_zero zero
  have le := A.rank_le_card_width
  have lt : ¬2 + A.rank ≤ Fintype.card ι :=
    fun drop => nd (VariableOrbitMassCorank.dvd (K:=ZMod q) X drop)
  change A.rank + 1 = Fintype.card ι
  omega

/-- If every cofactor vanishes modulo q, cancel q from the adjugate
identity and take determinants to obtain the second factor of q. -/
theorem square (dv : (q:ℤ) ∣ X.det) (all : ∀ i j, (q:ℤ) ∣ X.adjugate i j) :
    (q:ℤ)^2 ∣ X.det := by
  obtain ⟨d,hd⟩ := dv
  choose Y hY using all
  let A := Matrix.of Y
  have batch : X.adjugate = (q:ℤ) • A := by
    ext i j
    exact hY i j
  have eq := X.mul_adjugate
  rw [batch,Matrix.mul_smul,hd,mul_smul] at eq
  have nz : (q:ℤ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  have prod : X * A = d • (1 : Matrix ι ι ℤ) := by
    ext i j
    exact mul_left_cancel₀ nz (congrArg (fun T : Matrix ι ι ℤ => T i j) eq)
  have det := congrArg Matrix.det prod
  rw [det_mul,det_smul,det_one,mul_one] at det
  have pow : (q:ℤ) ∣ d^Fintype.card ι := by
    rw [← det,hd]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have part := (Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow pow
  rw [hd,sq]
  exact mul_dvd_mul_left _ part

theorem entry (dv : (q:ℤ) ∣ X.det) (nd : ¬(q:ℤ)^2 ∣ X.det) :
    ∃ i j : ι, (X.adjugate i j : ZMod q) ≠ 0 := by
  by_contra! all
  exact nd (square X dv fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (all i j))

def alter (q : ℕ) (i j : ι) (c : ℤ) : Matrix ι ι ℤ :=
  X.updateRow i (X i + ((q:ℤ)*c) • Pi.single j 1)

theorem variation (q : ℕ) (i j : ι) (c : ℤ) :
    (alter X q i j c).det = X.det + q*c*X.adjugate j i := by
  rw [alter,det_updateRow_add,updateRow_eq_self,det_updateRow_smul,adjugate_apply]

theorem residue {i j : ι} (nz : (X.adjugate j i:ZMod q) ≠ 0)
    {d : ℤ} (hd : X.det = q*d) (c : ℤ) :
    (q:ℤ)^2 ∣ (alter X q i j c).det ↔ (c:ZMod q) = -(d:ZMod q) / X.adjugate j i := by
  have pos : (q:ℤ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  rw [variation,hd,mul_assoc,←mul_add,sq,mul_dvd_mul_iff_left pos,
    ←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_mul,eq_div_iff nz,
    add_eq_zero_iff_neg_eq,eq_comm]

/-- When the determinant vanishes modulo q, it has valuation exactly one
iff a single-entry change by q times a free integer has exactly one
residue giving divisibility by q², and that residue is nonzero. -/
theorem criterion (dv : (q:ℤ) ∣ X.det) :
    ¬(q:ℤ)^2 ∣ X.det ↔ ∃ (i j : ι) (r : ZMod q), r ≠ 0 ∧
      ∀ c : ℤ, (q:ℤ)^2 ∣ (alter X q i j c).det ↔ (c:ZMod q) = r := by
  constructor
  · intro nd
    obtain ⟨j,i,nz⟩ := entry X dv nd
    obtain ⟨d,hd⟩ := dv
    have ne : (d:ZMod q) ≠ 0 := by
      intro z
      apply nd
      rw [hd,sq]
      exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
    exact ⟨i,j,_,div_ne_zero (neg_ne_zero.mpr ne) nz,residue X nz hd⟩
  · rintro ⟨i,j,r,ne,h⟩ dvd
    apply ne
    simpa using ((h 0).mp (by simpa [variation] using dvd)).symm

#print axioms corank
#print axioms square
#print axioms entry
#print axioms variation
#print axioms residue
#print axioms criterion

end
end Proofs.Beal.VariableOrbitCMPerturb
