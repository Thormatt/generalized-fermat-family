module

public import Proofs.Beal.VariableOrbitPairSplit
import Mathlib.Tactic

/-! # Splitting any ordered-pair statistic into the two binary lifts -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairRecurrence
noncomputable section

open Filter Finset
open scoped Classical Topology
open VariableOrbitPlaneBox (primes space)
open VariableOrbitPairRatio (share half)
open VariableOrbitPairSplit (cover different)
set_option maxHeartbeats 1500000

variable {M N s r a t u : ℕ}

private theorem weight (M N s r t : ℕ) (F : ℕ → ℕ → Prop) (X : ℕ) :
    (((primes (2*M) t X).card:ℝ)/(primes M s X).card) * share (2*M) N t r F X =
      (#{x ∈ space (2*M) N t r X | F x.1 x.2}:ℝ)/(space M N s r X).card := by
  unfold share
  by_cases z : (primes (2*M) t X).card = 0
  · simp [space,card_eq_zero.mp z]
  have ne : ((primes (2*M) t X).card:ℝ) ≠ 0 := by exact_mod_cast z
  rw [space,space,card_product,card_product,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm,
    mul_left_comm ((primes M s X).card:ℝ),mul_div_mul_left _ _ ne]

theorem finite [NeZero M] (N r : ℕ) (F : ℕ → ℕ → Prop)
    (ts : t ≡ s [MOD M]) (us : u ≡ s [MOD M]) (ne : ¬ t ≡ u [MOD 2*M]) (X : ℕ) :
    share M N s r F X =
      ((primes (2*M) t X).card:ℝ)/(primes M s X).card * share (2*M) N t r F X +
      ((primes (2*M) u X).card:ℝ)/(primes M s X).card * share (2*M) N u r F X := by
  let A := fun D c => {x ∈ space D N c r X | F x.1 x.2}
  have eq : A M s = A (2*M) t ∪ A (2*M) u := by
    ext x
    simp only [A,space,mem_filter,mem_product,VariableOrbitPlaneBox.mem,mem_union]
    rw [cover (NeZero.pos M) ts us ne]
    tauto
  have dis : Disjoint (A (2*M) t) (A (2*M) u) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have f {c : ℕ} (h : x ∈ A (2*M) c) : x.1 ≡ c [MOD 2*M] :=
      (VariableOrbitPlaneBox.mem.mp (mem_product.mp (mem_filter.mp h).1).1).2.2
    exact ne ((f hx).symm.trans (f hy))
  rw [weight,weight,←add_div,←Nat.cast_add]
  change ((A M s).card:ℝ) / _ = ((↑((A (2*M) t).card+(A (2*M) u).card)):ℝ) / _
  rw [eq,card_union_of_disjoint dis]

private theorem part [NeZero M] (N r : ℕ) (F : ℕ → ℕ → Prop)
    (co : s.Coprime M) (even : 2∣M) (ts : t ≡ s [MOD M]) :
    Tendsto (fun X => (((primes (2*M) t X).card:ℝ)/(primes M s X).card - 1/2) *
      share (2*M) N t r F X) atTop (𝓝 0) := by
  have lim := ((half co even ts).sub (tendsto_const_nhds (x:=(1/2:ℝ)))).norm
  rw [sub_self,norm_zero] at lim
  refine squeeze_zero_norm (fun X => ?_) lim
  rw [norm_mul,Real.norm_eq_abs (share _ _ _ _ _ _),
    abs_of_nonneg (VariableOrbitPairRatio.nonneg ..)]
  exact mul_le_of_le_one_right (norm_nonneg _) (VariableOrbitPairRatio.le_one ..)

theorem split [NeZero M] (F : ℕ → ℕ → Prop) (co : s.Coprime M)
    (pos : 0<a) (dv : 2^a∣M) (ts : t ≡ s [MOD M]) (us : u ≡ s [MOD M])
    (et : t ≡ 1+2^a [MOD 2^(a+1)]) (eu : u ≡ 1 [MOD 2^(a+1)]) :
    Tendsto (fun X => share M N s r F X -
      (share (2*M) N t r F X + share (2*M) N u r F X)/2) atTop (𝓝 0) := by
  have even := (dvd_pow_self 2 pos.ne').trans dv
  have lim := (part N r F co even ts).add (part N r F co even us)
  rw [add_zero] at lim
  refine lim.congr' (Eventually.of_forall fun X => ?_)
  dsimp only
  rw [finite N r F ts us (different dv et eu)]
  ring

#print axioms finite
#print axioms split

end
end Proofs.Beal.VariableOrbitPairRecurrence
