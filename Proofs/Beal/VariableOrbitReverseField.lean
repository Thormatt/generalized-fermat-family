module

public import Proofs.Beal.VariableOrbitReverseMobius
public import Proofs.Beal.VariableOrbitReverseDiscrepancy
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # Full field counts and progression counts on every power subgroup -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseField
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitReverseMobius (tally roots)
variable {p : ℕ} [hp : Fact p.Prime]
local notation "P" => ZMod p

def f (p : ℕ) (i : ℕ) : ZMod p := 4*(i:ZMod p)+2

theorem full (p : ℕ) [h : Fact p.Prime] :
    tally univ (id : ZMod p → ZMod p) (p-1) = (p-1).totient := by
  have e := IsCyclic.card_orderOf_eq_totient (α:=(ZMod p)ˣ)
    (show p-1 ∣ Fintype.card (ZMod p)ˣ by rw [ZMod.card_units])
  rw [←e]
  symm
  unfold tally
  apply card_bij (fun (x : (ZMod p)ˣ) _ => (x:ZMod p))
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _,by simpa [orderOf_units] using (mem_filter.mp hu).2⟩
  · exact fun _ _ _ _ eq => Units.ext eq
  intro x hx
  have ord : orderOf x=p-1 := (mem_filter.mp hx).2
  have nz : x≠0 := by
    rintro rfl
    rw [orderOf_zero] at ord
    have := h.out.one_lt
    omega
  exact ⟨Units.mk0 x nz,mem_filter.mpr ⟨mem_univ _,
    by rw [←orderOf_units];exact ord⟩,rfl⟩

theorem discrepancy {N B d : ℕ} (large : 2<p) (short : N≤p) (pos : 0<B) (small : B≤p)
    (scale : p^2≤B^3) (hd : 0<d) :
    |(roots (range N) (f p) d:ℝ) - (N:ℝ)*(roots univ (id : P → P) d:ℝ)/p| ≤ 2*(B:ℝ) := by
  let S : Finset P := univ.filter (fun x => x^d=1)
  have one : 1∈S := by simp [S]
  have off : 0∉S := by simp [S,zero_pow hd.ne']
  have mul : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S := by
    intro a ha b hb
    simp only [S,mem_filter,mem_univ,true_and] at *
    rw [mul_pow,ha,hb,mul_one]
  have eq : roots (range N) (f p) d = #{i ∈ range N | 4*((i:ℕ):P)+2 ∈ S} := by
    apply congrArg Finset.card
    ext i
    rw [mem_filter,mem_filter]
    simp [S,f]
  have eq' : roots univ (id : P → P) d = #S := by
    unfold roots
    apply congrArg Finset.card
    ext i
    simp [S]
  rw [eq,eq']
  exact VariableOrbitReverseDiscrepancy.sharp large short pos small scale S one off mul

#print axioms full
#print axioms discrepancy

end
end Proofs.Beal.VariableOrbitReverseField
