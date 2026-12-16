module

public import Proofs.Beal.VariableOrbitBridgeHeight
public import Proofs.Beal.VariableOrbitBridgeLoss
import all Proofs.Beal.VariableOrbitBridgeDeterminant
import Mathlib.Tactic

/-! # Uniform resultant bound and the number of exceptional larger primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeDegree
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableOrbitBernoulliRows (form oddPart)
open VariableOrbitBernoulliNumerator (primitive)
open VariableOrbitReverseResultant (factor reduce nonzero)
open VariableOrbitBridgeHeight (size scale height)
open VariableOrbitBridgeLoss (Bad count)
variable {p n L c d D : ℕ}

private theorem factorial (hp : p ≤ L) (hl : 2 ≤ L) (hd : d ≤ 2*p) :
    d.factorial * (L^c)^d ≤ L^(((2+c)*2)*p) := by
  have cap : d ≤ L^2 := hd.trans (by rw [sq]; exact Nat.mul_le_mul hl hp)
  calc
    _ ≤ (L^2)^d * (L^c)^d :=
      Nat.mul_le_mul_right _ (d.factorial_le_pow.trans (Nat.pow_le_pow_left cap _))
    _ = L^((2+c)*d) := by rw [←mul_pow,←pow_add,←pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hd)

theorem scaled (M : Matrix (Fin d) (Fin d) ℚ)
    (hp : p ≤ L) (hl : 2 ≤ L) (hd : d ≤ 2*p) (pos : 0 < D)
    (small : ∀ i j, VariableOrbitBridgeEntry.Small L c D (M i j)) :
    M.det.num.natAbs ≤ L^(((2+c)*2)*p) := by
  unfold VariableOrbitBridgeEntry.Small at small
  choose f scale le using small
  let A : Matrix (Fin d) (Fin d) ℤ := Matrix.of f
  have cap : A.det.natAbs ≤ L^(((2+c)*2)*p) :=
    (VariableOrbitBridgeDeterminant.integral A le).trans (factorial hp hl hd)
  have eq : A.map (fun x => (x:ℚ)) = (D:ℚ) • M := by
    ext i j
    exact scale i j
  have det : (A.det:ℚ) = (D:ℚ)^d * M.det := by
    rw [Int.cast_det,eq,Matrix.det_smul,Fintype.card_fin]
  have nz : (D:ℚ)^d ≠ 0 := by positivity
  by_cases zero : A.det = 0
  · rw [zero,Int.cast_zero] at det
    rw [(mul_eq_zero.mp det.symm).resolve_left nz]
    simp
  apply le_trans _ cap
  apply Int.natAbs_le_of_dvd_ne_zero _ zero
  have div := Rat.num_dvd A.det (show (D:ℤ)^d ≠ 0 by positivity)
  rwa [Rat.divInt_eq_div,Int.cast_pow,Int.cast_natCast,det,mul_div_cancel_left₀ _ nz] at div

variable [Fact p.Prime]
local notation "B" => VariableOrbitBridgeEntry.Small L (4*n) (scale p n)

private theorem matrix (large : 2 < p) (hp : p ≤ L) (hn : 0 < n) (nn : n ≤ L)
    (g : (ZMod p)ˣ) (r s : ℕ) (i j : Fin (r+s)) :
    B (Polynomial.sylvester (oddPart p) (form g n) r s i j) := by
  have hz : B 0 := ⟨0,by simp,by simp⟩
  have ho : B 1 := ⟨scale p n,by simp,by simpa using (size (by omega) hn hp nn).2⟩
  induction j using Fin.addCases
  · simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left]
    split
    · rw [form,Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow,sum_ite_eq,mem_range]
      split
      · exact height (by omega) hn hp nn (ZMod.val_lt _).le
      · exact hz
    · exact hz
  · simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right]
    split
    · rw [oddPart,Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_one]
      split <;> split
      · omega
      · simpa using ho
      · simpa using ho
      · simpa using hz
    · exact hz

theorem numerator (large : 2 < p) (hp : p ≤ L) (hn : 0 < n) (nn : n ≤ L)
    (g : (ZMod p)ˣ) : (factor g n).num.natAbs ≤ L^((8*n+4)*p) := by
  rw [show 8*n+4 = (2+4*n)*2 by omega]
  exact scaled _ hp (by omega) (VariableOrbitBridgePolynomial.degree g n)
    (size (by omega) hn hp nn).1 (matrix large hp hn nn g _ _)

theorem loss (large : 2 < p) (odd : Odd n) (S : Finset ℕ)
    (gt : ∀ q ∈ S, p < q) (lt : ∀ q ∈ S, n < q) :
    (Bad p n S).card ≤ (8*n+4)*p := by
  let g := (primitive p).choose
  have gen : orderOf g=p-1 := (primitive p).choose_spec
  apply count _ (by omega : 1 < max p n) (Rat.num_ne_zero.mpr (nonzero large gen odd))
    (numerator large (le_max_left p n) odd.pos (le_max_right p n) g)
  intro q h
  obtain ⟨mem,inst,bad⟩ := mem_filter.mp h
  have greater := gt q mem
  refine ⟨inst.out,max_lt greater (lt q mem),?_⟩
  by_contra cop
  apply bad
  rw [VariableOrbitBernoulliOdd.criterion large (inst.out.odd_of_ne_two (by omega)) gen,
    isCoprime_comm]
  exact (reduce large greater.ne odd (lt q mem)).mp cop

#print axioms scaled
#print axioms numerator
#print axioms loss

end
end Proofs.Beal.VariableOrbitBridgeDegree
