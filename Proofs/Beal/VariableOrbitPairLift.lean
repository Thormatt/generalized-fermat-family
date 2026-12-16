module

public import Proofs.Beal.VariableOrbitPairRecurrence
public import Proofs.Beal.VariableOrbitPlaneEscape
import Mathlib.Tactic

/-! # Passing from an odd modulus to its reduced lift -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairLift
noncomputable section

open Filter Finset
open scoped Classical Topology
open VariableOrbitPlaneBox (primes)
open VariableOrbitPairRatio (share)
set_option maxHeartbeats 1200000

private theorem weighted {M s t : ℕ} (N r : ℕ) (F : ℕ → ℕ → Prop) {c : ℝ}
    (h : Tendsto (fun X => ((primes (2*M) t X).card:ℝ)/(primes M s X).card) atTop (𝓝 c)) :
    Tendsto (fun X => (((primes (2*M) t X).card:ℝ)/(primes M s X).card - c) *
      share (2*M) N t r F X) atTop (𝓝 0) := by
  have lim := (h.sub (tendsto_const_nhds (x:=c))).norm
  rw [sub_self,norm_zero] at lim
  refine squeeze_zero_norm (fun X => ?_) lim
  rw [norm_mul,Real.norm_eq_abs (share _ _ _ _ _ _),
    abs_of_nonneg (VariableOrbitPairRatio.nonneg ..)]
  exact mul_le_of_le_one_right (norm_nonneg _) (VariableOrbitPairRatio.le_one ..)

private theorem even_class {M s t : ℕ} [NeZero M] (co : s.Coprime M) (even : 2∣t) :
    Tendsto (fun X => ((primes (2*M) t X).card:ℝ)/(primes M s X).card) atTop (𝓝 0) := by
  have lim : Tendsto (fun X => (1:ℝ)/(primes M s X).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (VariableOrbitPlaneEscape.many co))
  refine squeeze_zero (fun _ => by positivity) (fun X => ?_) lim
  have c : primes (2*M) t X ⊆ {2} := by
    intro p hp
    obtain ⟨pr,_,eq⟩ := VariableOrbitPlaneBox.mem.mp hp
    have dvd : 2∣p := (eq.dvd_iff (dvd_mul_right 2 M)).mpr even
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp dvd).symm
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast ((card_le_card c).trans_eq (card_singleton _))) (by positivity)

theorem lift {M N s r : ℕ} [NeZero M] (F : ℕ → ℕ → Prop)
    (co : s.Coprime M) (odd : Odd M) :
    ∃ u : ℕ, u.Coprime (2*M) ∧ u ≡ 1 [MOD 2] ∧
      Tendsto (fun X => share M N s r F X - share (2*M) N u r F X) atTop (𝓝 0) := by
  obtain ⟨u,one,us⟩ := Nat.chineseRemainder odd.coprime_two_left 1 s
  have unit : u.Coprime (2*M) := Nat.coprime_mul_iff_right.mpr
    ⟨one.gcd_eq.trans (Nat.coprime_one_left _),us.gcd_eq.trans co⟩
  refine ⟨u,unit,one,?_⟩
  have even : 2 ∣ u+M := by
    have o : Odd u := Nat.odd_iff.mpr one
    exact (o.add_odd odd).two_dvd
  have sub : u+M ≡ s [MOD M] := Nat.add_modulus_modEq_iff.mpr us
  have ne : ¬u+M ≡ u [MOD 2*M] := by
    rw [Nat.add_modEq_left_iff]
    exact Nat.not_dvd_of_pos_of_lt (NeZero.pos M) (by rw [two_mul];exact Nat.lt_add_of_pos_right (NeZero.pos M))
  have rat := VariableOrbitPairRatio.ratio co unit
  have pos : (0:ℝ)<M.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  rw [Nat.totient_two_mul_of_odd odd,div_self pos.ne'] at rat
  have lim := (weighted N r F (even_class co even)).add (weighted N r F rat)
  rw [zero_add] at lim
  refine lim.congr' (Eventually.of_forall fun X => ?_)
  dsimp only
  rw [VariableOrbitPairRecurrence.finite N r F sub us ne]
  ring

#print axioms lift

end
end Proofs.Beal.VariableOrbitPairLift
