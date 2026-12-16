module

public import Proofs.Beal.VariableOrbitOddAuxCount
public import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

/-! # Counting prime conductors in a finite cover of residue classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddAuxPrimeCount
open Finset Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

variable {M : ℕ} [NeZero M] {P : ℕ → Prop}

/-- The number of primes up to x that satisfy P. -/
def count (P : ℕ → Prop) (x : ℝ) : ℕ := #{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ P p}

theorem split (P Q : ℕ → Prop) (x : ℝ) :
    count (fun n => Q n ∧ P n) x + count (fun n => Q n ∧ ¬P n) x = count Q x := by
  simpa only [count,filter_filter,and_assoc] using
    (card_filter_add_card_filter_not (s:=(Ioc 0 ⌊x⌋₊).filter (fun n => n.Prime ∧ Q n)) P)

theorem progression {a : ℕ} (ha : a.Coprime M) :
    Tendsto (fun x : ℝ => (count (fun n => n ≡ a [MOD M]) x : ℝ) * Real.log x / x)
      atTop (𝓝 (M.totient:ℝ)⁻¹) := by
  simpa [count] using Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha

theorem cover (S : Finset (ZMod M))
    (h : ∀ p : ℕ, p.Prime → M<p → P p → (p:ZMod M) ∈ S) (x : ℝ) :
    count P x ≤ M+1 + ∑ a ∈ S, count (fun n => n ≡ a.val [MOD M]) x := by
  let T (a : ZMod M) := (Ioc 0 ⌊x⌋₊).filter (fun n => n.Prime ∧ n ≡ a.val [MOD M])
  have sub : (Ioc 0 ⌊x⌋₊).filter (fun n => n.Prime ∧ P n) ⊆ range (M+1) ∪ S.biUnion T := by
    intro n hn
    obtain ⟨hx,hp,t⟩ := mem_filter.mp hn
    rcases le_or_gt n M with le|lt
    · exact mem_union_left _ (mem_range.mpr (by omega))
    refine mem_union_right _ (mem_biUnion.mpr ⟨(n:ZMod M),h n hp lt t,
      mem_filter.mpr ⟨hx,hp,?_⟩⟩)
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (ZMod.natCast_zmod_val _).symm
  have bd := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_range _).le card_biUnion_le))
  simpa [count,T] using bd

theorem scaled (S : Finset (ZMod M))
    (h : ∀ p : ℕ, p.Prime → M<p → P p → (p:ZMod M) ∈ S)
    {x : ℝ} (hx : 1 < x) :
    (count P x : ℝ)*Real.log x/x ≤ (↑(M+1:ℕ):ℝ)*(Real.log x/x) +
      ∑ a ∈ S, (count (fun n => n ≡ a.val [MOD M]) x:ℝ)*Real.log x/x := by
  have w := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (cover S h x))
    (div_nonneg (Real.log_pos hx).le (by linarith : 0≤x))
  simpa only [Nat.cast_add,Nat.cast_sum,add_mul,sum_mul,mul_div_assoc] using w

theorem sieve_limit (S : Finset (ZMod M)) (units : ∀ a ∈ S, IsUnit a) :
    Tendsto (fun x : ℝ => (↑(M+1:ℕ):ℝ)*(Real.log x/x) +
      ∑ a ∈ S, (count (fun n => n ≡ a.val [MOD M]) x:ℝ)*Real.log x/x)
      atTop (𝓝 ((S.card:ℝ)/(M.totient:ℝ))) := by
  have cp (a : ZMod M) (ha : a ∈ S) : a.val.Coprime M :=
    (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact units a ha)
  have z : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have lim := (z.const_mul (↑(M+1:ℕ):ℝ)).add
    (tendsto_finsetSum S (fun a ha => progression (cp a ha)))
  rw [mul_zero,zero_add,sum_const,nsmul_eq_mul,←div_eq_mul_inv] at lim
  exact lim

#print axioms scaled
#print axioms sieve_limit

end
end Proofs.Beal.VariableOrbitOddAuxPrimeCount
